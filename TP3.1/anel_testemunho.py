# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.26.0"
app = marimo.App(width="medium")

with app.setup:
    import itertools
    import time
    from collections import deque

    import marimo as mo
    import z3


@app.cell
def _():
    mo.md(r"""
    # TP3 — Exercício 1: Exclusão mútua num anel com testemunho

    ## Alínea 1 — o SFOTS proposicional (R1)

    Registo da conversa com o assistente: [`public/chat_images/sfots.png`](public/chat_images/sfots.png)

    ### Representação escolhida

    O SFOTS $\Sigma = \langle \mathsf{X}, \mathsf{I}, \mathsf{T}, \mathsf{E}\rangle$
    é representado por uma classe `SFOTS`, construída por `anel(N, regenera=False)`.

    **Estado.** Um estado é uma **lista Python** de $3N$ variáveis `Bool` do Z3,
    organizada por blocos:

    $$[\,w_0,\dots,w_{N-1},\; c_0,\dots,c_{N-1},\; t_0,\dots,t_{N-1}\,]$$

    Os acessores `S.w(X, i)`, `S.c(X, i)` e `S.t(X, i)` devolvem a variável do
    processo $i$ (com índice módulo $N$) em **qualquer** cópia `X` do estado,
    pelo que nenhuma fórmula depende dos nomes concretos das variáveis.

    **Cópias das variáveis.** `S.estado(sufixo)` cria uma cópia nova do vetor
    de estado, com os nomes sufixados (`w0_3`, `c1_3`, …). `S.estados(k)`
    devolve as $k+1$ cópias $\mathsf{X}_0,\dots,\mathsf{X}_k$ usadas pelo BMC,
    pela $k$-indução e pelo algoritmo de interpolantes. Por conveniência, o
    objeto guarda já `S.X` e o vetor de "clones" `S.Xp` (nomes `w0'`, …).

    **Predicados.** $\mathsf{I}$, $\mathsf{E}$ e $\mathsf{T}$ são **métodos**
    que recebem as cópias sobre as quais se instanciam:

    | predicado | método | fórmula sobre `S.X`, `S.Xp` |
    |---|---|---|
    | $\mathsf{I}(\mathsf{X})$ | `S.init(X)` | `S.I` |
    | $\mathsf{E}(\mathsf{X})$ | `S.erro(X)` | `S.E` |
    | $\mathsf{T}(\mathsf{X},\mathsf{X}')$ | `S.trans(X, Y)` | `S.T` |

    Para fórmulas que não foram construídas por um destes métodos (por exemplo,
    um invariante devolvido por um algoritmo), `S.renomeia(f, X, Y)` substitui
    as variáveis de `X` pelas de `Y`, e dá $\mathsf{inv}(\mathsf{X}')$ a partir
    de $\mathsf{inv}(\mathsf{X})$.

    **Transição.** Cada regra é descrita por uma guarda e por uma lista de
    efeitos (atribuições a variáveis do estado seguinte). A fórmula de um passo
    da regra $r$ pelo processo $i$ é

    $$\tau_{r,i}(\mathsf{X},\mathsf{X}') \;\equiv\; \mathit{guarda}_{r}(\mathsf{X}, i)
    \;\land\; \bigwedge_{x \in \mathit{ef}_{r,i}} x' = v_x
    \;\land\; \bigwedge_{x \notin \mathit{ef}_{r,i}} x' = x$$

    em que a última conjunção é a **condição de moldura**: todas as variáveis
    que a regra não menciona — incluindo as de todos os outros processos —
    mantêm o valor. Isto garante que em cada transição se move um único
    processo. A relação de transição é a disjunção
    $\mathsf{T} \equiv \bigvee_{r,i} \tau_{r,i}$, sobre as regras
    *pedir*, *entrar*, *sair*, *passar* e, se `regenera=True`, *regenerar*.

    `S.transicoes(X, Y)` devolve os pares `(regra, i)` com a respetiva
    fórmula $\tau_{r,i}$. Esta decomposição será usada para identificar, em
    cada passo de um traço, qual a regra e qual o processo que se moveram
    (R4), e para construir os ramos do CFA do PDR (R3).

    Exige-se $N \ge 2$: com $N = 1$ o estado de erro seria vazio e, nas regras
    *sair* e *passar*, o processo seria o seu próprio sucessor
    ($t_i' = \mathtt{False}$ e $t_{i+1}' = \mathtt{True}$ sobre a mesma
    variável).
    """)


@app.class_definition
class SFOTS:
    """SFOTS proposicional do anel com testemunho com N processos.

    Estado: lista de 3N `z3.Bool`, por blocos [w_0..w_{N-1}, c_0..c_{N-1}, t_0..t_{N-1}].
    """

    TIPOS = ("w", "c", "t")

    def __init__(self, N, regenera=False):
        if N < 2:
            raise ValueError("o anel precisa de N >= 2 processos")
        self.N = N
        self.regenera = regenera
        self.nomes = [f"{tipo}{i}" for tipo in self.TIPOS for i in range(N)]

        # (guarda, efeitos) de cada regra; os efeitos são triplos (tipo, processo, valor)
        self.regras = {
            "pedir": (
                lambda X, i: self.inativo(X, i),
                lambda i: [("w", i, True)],
            ),
            "entrar": (
                lambda X, i: z3.And(self.w(X, i), self.t(X, i)),
                lambda i: [("w", i, False), ("c", i, True)],
            ),
            "sair": (
                lambda X, i: self.c(X, i),
                lambda i: [("c", i, False), ("t", i, False), ("t", self.suc(i), True)],
            ),
            "passar": (
                lambda X, i: z3.And(self.inativo(X, i), self.t(X, i)),
                lambda i: [("t", i, False), ("t", self.suc(i), True)],
            ),
        }
        if regenera:
            self.regras["regenerar"] = (
                lambda X, i: z3.And(self.w(X, i), z3.Not(self.t(X, i))),
                lambda i: [("t", i, True)],
            )

        # cópias por omissão: X e os "clones" X'
        self.X = self.estado()
        self.Xp = self.estado("'")
        self.I = self.init(self.X)
        self.E = self.erro(self.X)
        self.T = self.trans(self.X, self.Xp)

    # ---------------------------------------------------------------- variáveis
    def estado(self, sufixo=""):
        """Uma cópia nova do vetor de estado, com os nomes sufixados."""
        return [z3.Bool(f"{nome}{sufixo}") for nome in self.nomes]

    def estados(self, k, prefixo=""):
        """As k+1 cópias X_0, ..., X_k (o prefixo distingue desdobramentos diferentes)."""
        return [self.estado(f"_{prefixo}{j}") for j in range(k + 1)]

    def suc(self, i):
        return (i + 1) % self.N

    def _ind(self, tipo, i):
        return self.TIPOS.index(tipo) * self.N + i % self.N

    def w(self, X, i):
        return X[self._ind("w", i)]

    def c(self, X, i):
        return X[self._ind("c", i)]

    def t(self, X, i):
        return X[self._ind("t", i)]

    def inativo(self, X, i):
        return z3.And(z3.Not(self.w(X, i)), z3.Not(self.c(X, i)))

    # --------------------------------------------------------------- predicados
    def init(self, X):
        """I(X): todos inativos e só o processo 0 tem o testemunho."""
        return z3.And(
            [self.inativo(X, i) for i in range(self.N)]
            + [self.t(X, 0)]
            + [z3.Not(self.t(X, i)) for i in range(1, self.N)]
        )

    def erro(self, X):
        """E(X): dois processos na secção crítica."""
        return z3.Or(
            [
                z3.And(self.c(X, i), self.c(X, j))
                for i, j in itertools.combinations(range(self.N), 2)
            ]
        )

    def passo(self, regra, i, X, Y):
        """tau_{regra,i}(X, Y): guarda, efeitos e condição de moldura."""
        guarda, efeitos = self.regras[regra]
        novos = {self._ind(tipo, j): v for tipo, j, v in efeitos(i)}
        partes = [guarda(X, i)]
        for k, (x, y) in enumerate(zip(X, Y)):
            if k in novos:
                partes.append(y if novos[k] else z3.Not(y))
            else:
                partes.append(y == x)
        return z3.And(partes)

    def transicoes(self, X, Y):
        """Lista de (regra, processo, tau_{regra,processo}(X, Y))."""
        return [
            (regra, i, self.passo(regra, i, X, Y))
            for regra in self.regras
            for i in range(self.N)
        ]

    def trans(self, X, Y):
        """T(X, Y): disjunção de todos os passos de todas as regras."""
        return z3.Or([tau for _, _, tau in self.transicoes(X, Y)])

    def renomeia(self, f, X, Y):
        """Instancia sobre Y uma fórmula f escrita sobre X."""
        return z3.substitute(f, *zip(X, Y))

    # ------------------------------------------------------- estados concretos
    def valor(self, modelo, X):
        """O estado concreto (tuplo de bool) que o modelo atribui à cópia X."""
        return tuple(
            z3.is_true(modelo.eval(x, model_completion=True)) for x in X
        )

    def fixa(self, s, X):
        """Fórmula que fixa a cópia X no estado concreto s."""
        return z3.And([x if v else z3.Not(x) for x, v in zip(X, s)])

    def mostra(self, s):
        """Estado concreto legível: por processo, I (inativo), W (espera),
        C (crítica) ou ! (w e c ao mesmo tempo), com * se tiver o testemunho."""
        N = self.N
        cel = []
        for i in range(N):
            w, c, t = s[i], s[N + i], s[2 * N + i]
            letra = "!" if (w and c) else "C" if c else "W" if w else "I"
            cel.append(f"{i}:{letra}{'*' if t else ' '}")
        return "  ".join(cel)

    def __repr__(self):
        variante = ", regenera" if self.regenera else ""
        return f"SFOTS(anel, N={self.N}{variante}, regras={list(self.regras)})"


@app.function
def anel(N, regenera=False):
    """O SFOTS do anel com testemunho com N processos (R1)."""
    return SFOTS(N, regenera)


@app.cell
def _():
    mo.md(r"""
    ### Exemplo: o anel com $N = 3$
    """)


@app.cell
def _():
    S3 = anel(3)

    def _conj(_f):
        return " ∧ ".join(str(_p) for _p in _f.children())

    _linhas = [
        f"S     = {S3}",
        f"X     = {S3.X}",
        f"X'    = {S3.Xp}",
        f"I(X)  = {_conj(S3.I)}",
        f"E(X)  = {' ∨ '.join(str(_p) for _p in S3.E.children())}",
        "",
        "Passos τ que compõem T(X, X') (guarda ∧ efeitos; omitem-se as",
        "igualdades x' == x da condição de moldura):",
    ]
    for _r, _i, _tau in S3.transicoes(S3.X, S3.Xp):
        _sem_moldura = [_p for _p in z3.simplify(_tau).children() if not z3.is_eq(_p)]
        _linhas.append(f"  {_r:>9} {_i}:  {' ∧ '.join(map(str, _sem_moldura))}")
    mo.md("```text\n" + "\n".join(_linhas) + "\n```")
    return (S3,)


@app.cell
def _():
    mo.md(r"""
    ### Instanciação sobre $\mathsf{X}_0,\dots,\mathsf{X}_k$

    Desdobrando $\mathsf{I}(\mathsf{X}_0) \land \bigwedge_{j<k}\mathsf{T}(\mathsf{X}_j,\mathsf{X}_{j+1})$
    com $k = 4$ obtém-se um traço qualquer do sistema. Com a decomposição de
    $\mathsf{T}$ em passos $\tau_{r,i}$ identifica-se, em cada passo, qual a
    regra e qual o processo que se moveram.
    """)


@app.cell
def _(S3):
    _k = 4
    _Xs = S3.estados(_k)
    _s = z3.Solver()
    _s.add(S3.init(_Xs[0]))
    _s.add([S3.trans(_Xs[_i], _Xs[_i + 1]) for _i in range(_k)])
    # força o processo 0 a entrar na secção crítica no último estado
    _s.add(S3.c(_Xs[_k], 0))
    assert _s.check() == z3.sat
    _m = _s.model()
    _tr = [S3.valor(_m, _X) for _X in _Xs]
    _linhas = [f"X_0: {S3.mostra(_tr[0])}"]
    for _j in range(_k):
        _passos = [
            f"{_r} {_i}"
            for _r, _i, _tau in S3.transicoes(_Xs[_j], _Xs[_j + 1])
            if z3.is_true(_m.eval(_tau, model_completion=True))
        ]
        _linhas.append(f"     --[{', '.join(_passos)}]-->")
        _linhas.append(f"X_{_j + 1}: {S3.mostra(_tr[_j + 1])}")
    mo.md("```text\n" + "\n".join(_linhas) + "\n```")


@app.cell
def _():
    mo.md(r"""
    ### Validação de $\mathsf{T}$ contra uma semântica explícita

    Para confirmar que a codificação simbólica corresponde às tabelas do
    enunciado, escreve-se uma função de sucessores **explícita**, em Python
    puro e sem Z3, transcrita diretamente das regras. Depois compara-se, para
    $N = 2, 3$ e para as duas variantes, o conjunto de todos os pares
    $(s, s')$ que satisfazem $\mathsf{T}$ (obtidos enumerando os modelos de
    $\mathsf{T}(\mathsf{X},\mathsf{X}')$) com o conjunto dado pela função
    explícita, sobre **todos** os $2^{3N}$ estados (e não só os acessíveis).
    Confirma-se também que $\mathsf{I}$ tem um único modelo.

    A mesma função explícita servirá de referência independente na pesquisa
    em largura pedida em "Como testar".
    """)


@app.function
def sucessores(N, s, regenera=False):
    """Sucessores explícitos (regra, processo, s') de um estado concreto s,
    com s = (w_0..w_{N-1}, c_0..c_{N-1}, t_0..t_{N-1})."""
    w, c, t = list(s[:N]), list(s[N : 2 * N]), list(s[2 * N :])
    res = []

    def junta(regra, i, w2, c2, t2):
        res.append((regra, i, tuple(w2 + c2 + t2)))

    for i in range(N):
        j = (i + 1) % N
        if not w[i] and not c[i]:  # pedir
            w2 = w.copy()
            w2[i] = True
            junta("pedir", i, w2, c, t)
        if w[i] and t[i]:  # entrar
            w2, c2 = w.copy(), c.copy()
            w2[i], c2[i] = False, True
            junta("entrar", i, w2, c2, t)
        if c[i]:  # sair
            c2, t2 = c.copy(), t.copy()
            c2[i], t2[i], t2[j] = False, False, True
            junta("sair", i, w, c2, t2)
        if not w[i] and not c[i] and t[i]:  # passar
            t2 = t.copy()
            t2[i], t2[j] = False, True
            junta("passar", i, w, c, t2)
        if regenera and w[i] and not t[i]:  # regenerar
            t2 = t.copy()
            t2[i] = True
            junta("regenerar", i, w, c, t2)
    return res


@app.function
def modelos(f, vs):
    """Todos os modelos de f projetados nas variáveis vs (enumeração com bloqueio)."""
    s = z3.Solver()
    s.add(f)
    res = set()
    while s.check() == z3.sat:
        m = s.model()
        val = tuple(z3.is_true(m.eval(v, model_completion=True)) for v in vs)
        res.add(val)
        s.add(z3.Or([v != z3.BoolVal(b) for v, b in zip(vs, val)]))
    return res


@app.cell
def _():
    _linhas = []
    for _N in (2, 3):
        for _reg in (False, True):
            _S = anel(_N, _reg)
            _n = 3 * _N
            # I tem um único modelo: todos inativos, testemunho em 0
            _ini = modelos(_S.I, _S.X)
            _esperado = (False,) * (2 * _N) + (True,) + (False,) * (_N - 1)
            assert _ini == {_esperado}, (_N, _reg, _ini)
            # T coincide com a semântica explícita sobre todos os estados
            _pares_z3 = {
                (_p[:_n], _p[_n:]) for _p in modelos(_S.T, _S.X + _S.Xp)
            }
            _pares_py = {
                (_s, _s2)
                for _s in itertools.product((False, True), repeat=_n)
                for _r, _i, _s2 in sucessores(_N, _s, _reg)
            }
            assert _pares_z3 == _pares_py, (_N, _reg)
            # cada passo concreto é explicado exatamente pelas regras que o produzem
            for _s0 in itertools.product((False, True), repeat=_n):
                for _r, _i, _s1 in sucessores(_N, _s0, _reg):
                    _tau = _S.passo(_r, _i, _S.X, _S.Xp)
                    _chk = z3.Solver()
                    _chk.add(_S.fixa(_s0, _S.X), _S.fixa(_s1, _S.Xp), _tau)
                    assert _chk.check() == z3.sat, (_r, _i, _s0, _s1)
            _linhas.append(
                f"| {_N} | {'sim' if _reg else 'não'} | {2**_n} | {len(_pares_z3)} | ✓ |"
            )
    mo.md(
        "| $N$ | regenera | estados | pares $(s,s')$ em $\\mathsf{T}$ | $\\mathsf{T}$ = semântica explícita |\n"
        "|---|---|---|---|---|\n" + "\n".join(_linhas)
    )


@app.cell
def _():
    mo.md(r"""
    ## Alínea 2 — $k$-indução (R2)

    Registo da conversa com o assistente: [`public/chat_images/k-induction.png`](public/chat_images/k-induction.png)

    ### Formulação

    A propriedade de segurança é a negação do erro,
    $\mathsf{P}(\mathsf{X}) \equiv \neg\mathsf{E}(\mathsf{X})$: quer-se mostrar
    que todos os estados acessíveis a partir de $\mathsf{I}$ satisfazem
    $\mathsf{P}$. Com $k \ge 1$, a $k$-indução reduz esta prova a dois testes
    de satisfazibilidade sobre cópias $\mathsf{X}_0, \mathsf{X}_1, \dots$ do
    estado.

    **Caso base.** Nenhum dos primeiros $k$ estados de um traço que começa em
    $\mathsf{I}$ viola $\mathsf{P}$, isto é, é insatisfazível

    $$\mathsf{I}(\mathsf{X}_0) \;\land\; \bigwedge_{j=0}^{k-2}\mathsf{T}(\mathsf{X}_j,\mathsf{X}_{j+1})
    \;\land\; \bigvee_{j=0}^{k-1}\neg\mathsf{P}(\mathsf{X}_j)$$

    Se for satisfazível, o modelo é um traço **real**, de $\mathsf{I}$ até um
    estado que viola $\mathsf{P}$ (é o BMC até $k-1$ transições), e a
    propriedade é falsa. O traço é cortado no primeiro estado que viola
    $\mathsf{P}$.

    **Passo indutivo.** $k$ estados consecutivos que satisfazem $\mathsf{P}$
    nunca têm um sucessor que a viole, isto é, é insatisfazível

    $$\bigwedge_{j=0}^{k-1}\Big(\mathsf{P}(\mathsf{X}_j) \land \mathsf{T}(\mathsf{X}_j,\mathsf{X}_{j+1})\Big)
    \;\land\; \neg\mathsf{P}(\mathsf{X}_k)$$

    Aqui $\mathsf{X}_0$ **não** está restringido a $\mathsf{I}$: o solver
    pode partir de qualquer estado, acessível ou não. Por isso, um modelo
    $\mathsf{X}_0,\dots,\mathsf{X}_k$ é apenas um **contra-exemplo ao passo
    indutivo**, e não necessariamente um traço de erro.

    | caso base | passo indutivo | resultado |
    |---|---|---|
    | falha | — | `falso`: há um traço de erro |
    | ok | ok | `provado`: $\mathsf{P}$ é invariante |
    | ok | falha | `inconclusivo`: aumentar $k$ ou reforçar $\mathsf{P}$ |

    Se os dois testes passam, $\mathsf{P}$ vale em todos os estados acessíveis,
    por indução no comprimento do traço: os $k$ primeiros estados são cobertos
    pelo caso base, e cada estado seguinte é precedido por $k$ estados que
    satisfazem $\mathsf{P}$, pelo que o passo indutivo garante que também o
    satisfaz.

    ### Traços simples

    Um contra-exemplo ao passo pode ser esticado indefinidamente dando voltas
    a um ciclo de estados inacessíveis que satisfazem $\mathsf{P}$. No anel
    com $N \ge 3$, por exemplo, partindo de um estado com todos os processos
    inativos e dois testemunhos, a regra *passar* faz circular os dois
    testemunhos sem nunca os juntar; depois, dois processos com testemunho
    podem *pedir* e *entrar*. Assim, sem mais restrições, o passo indutivo
    falha para todo o $k$.

    Com a opção `simples`, o passo indutivo só considera **traços simples**,
    juntando a condição de que os estados são distintos dois a dois:

    $$\bigwedge_{0 \le i < j < k} \mathsf{X}_i \neq \mathsf{X}_j,
    \qquad \mathsf{X}_i \neq \mathsf{X}_j \;\equiv\; \bigvee_{x \in \mathsf{X}} x_i \neq x_j$$

    Basta comparar os primeiros $k$ estados: $\mathsf{X}_k$ é o único que viola
    $\mathsf{P}$, pelo que é necessariamente diferente de todos os outros.

    A restrição não compromete a correção. Se algum estado acessível violasse
    $\mathsf{P}$, o traço mais curto de $\mathsf{I}$ até ele não teria estados
    repetidos, e todos os seus estados exceto o último satisfariam
    $\mathsf{P}$. Se tiver no máximo $k$ estados, o caso base deteta-o; caso
    contrário, os seus últimos $k+1$ estados formam um contra-exemplo simples
    ao passo. Além disso, como o número de estados é finito ($2^{3N}$), para
    $k$ suficientemente grande deixa de haver caminhos simples com $k$ estados
    e o passo passa. O problema é que esse $k$ é o comprimento do maior
    caminho simples por estados que satisfazem $\mathsf{P}$, acessíveis ou
    não, e pode ser muito maior do que os valores de $k$ que é viável testar.

    ### Implementação

    `k_inducao(S, k, simples=False, prop=None)` cria $k$ cópias com prefixo
    `b` para o caso base (`S.estados(k - 1, "b")`) e $k+1$ cópias com prefixo
    `p` para o passo (`S.estados(k, "p")`), e resolve cada teste num solver
    próprio. O parâmetro `prop` é uma função que recebe uma cópia do estado e
    devolve a fórmula $\mathsf{P}$ sobre ela; por omissão é
    `lambda X: z3.Not(S.erro(X))`. Assim, pode depois reforçar-se a
    propriedade com um invariante, sem alterar a função.

    O resultado é um dicionário com as chaves `k`, `simples`, `base` (`"ok"`
    ou `"falha"`), `traco_base` (os estados concretos do traço de erro, ou
    `None`), `passo` (`"ok"` ou `"falha"`), `contraexemplo` (os $k+1$ estados
    concretos, ou `None`) e `resultado` (`"falso"`, `"provado"` ou
    `"inconclusivo"`).
    """)


@app.function
def k_inducao(S, k, simples=False, prop=None):
    """k-indução (R2) da propriedade `prop` sobre o SFOTS S.

    `prop` recebe uma cópia do estado e devolve a fórmula da propriedade;
    por omissão é a negação do erro. Com `simples=True`, o passo indutivo só
    considera traços simples (os primeiros k estados distintos dois a dois).
    """
    if k < 1:
        raise ValueError("a k-indução precisa de k >= 1")
    P = prop if prop is not None else (lambda X: z3.Not(S.erro(X)))

    # caso base: I(X_0), T entre as k cópias, e algum dos X_j viola P
    Xb = S.estados(k - 1, "b")
    sb = z3.Solver()
    sb.add(S.init(Xb[0]))
    sb.add([S.trans(Xb[j], Xb[j + 1]) for j in range(k - 1)])
    sb.add(z3.Or([z3.Not(P(X)) for X in Xb]))
    traco_base = None
    if sb.check() == z3.sat:
        m = sb.model()
        traco_base = []
        for X in Xb:
            traco_base.append(S.valor(m, X))
            if not z3.is_true(m.eval(P(X), model_completion=True)):
                break  # corta no primeiro estado que viola P

    # passo indutivo: P nos k primeiros, T entre as k+1 cópias, e X_k viola P
    Xi = S.estados(k, "p")
    si = z3.Solver()
    si.add([P(X) for X in Xi[:k]])
    si.add([S.trans(Xi[j], Xi[j + 1]) for j in range(k)])
    si.add(z3.Not(P(Xi[k])))
    if simples:
        # X_k já é diferente dos restantes, por ser o único que viola P
        si.add(
            [
                z3.Or([x != y for x, y in zip(A, B)])
                for A, B in itertools.combinations(Xi[:k], 2)
            ]
        )
    contraexemplo = None
    if si.check() == z3.sat:
        m = si.model()
        contraexemplo = [S.valor(m, X) for X in Xi]

    if traco_base is not None:
        resultado = "falso"
    elif contraexemplo is None:
        resultado = "provado"
    else:
        resultado = "inconclusivo"
    return {
        "k": k,
        "simples": simples,
        "base": "ok" if traco_base is None else "falha",
        "traco_base": traco_base,
        "passo": "ok" if contraexemplo is None else "falha",
        "contraexemplo": contraexemplo,
        "resultado": resultado,
    }


@app.cell
def _():
    mo.md(r"""
    ### Contra-exemplos ao passo indutivo

    Com $N = 3$ e traços simples, o passo indutivo falha para $k$ pequeno. Para
    confirmar que os contra-exemplos não são acessíveis sem depender do Z3,
    calcula-se o conjunto dos estados acessíveis com uma pesquisa em largura
    sobre a função explícita `sucessores`, em Python puro, e verifica-se que
    nenhum estado do contra-exemplo pertence a esse conjunto.

    Para explicar porquê, usam-se três factos sobre os estados acessíveis:

    - **f1** — há exatamente um testemunho: exatamente um $t_i$ é verdadeiro;
    - **f2** — quem está na secção crítica tem o testemunho: $\bigwedge_i (c_i \to t_i)$;
    - **f3** — nenhum processo está ao mesmo tempo à espera e na secção crítica:
      $\bigwedge_i \neg(w_i \land c_i)$.

    `factos_violados(N, s)` diz quais destes factos um estado concreto $s$
    viola. Cada estado do contra-exemplo é anotado com essa informação e com a
    indicação de ser ou não acessível.
    """)


@app.function
def acessiveis(N, regenera=False):
    """Estados acessíveis a partir de I, por pesquisa em largura com `sucessores`.

    Devolve um dicionário em que cada estado aponta para (predecessor, regra,
    processo), ou para None no caso do estado inicial.
    """
    inicial = (False,) * (2 * N) + (True,) + (False,) * (N - 1)
    pred = {inicial: None}
    fila = deque([inicial])
    while fila:
        s = fila.popleft()
        for regra, i, s2 in sucessores(N, s, regenera):
            if s2 not in pred:
                pred[s2] = (s, regra, i)
                fila.append(s2)
    return pred


@app.function
def factos_violados(N, s):
    """Lista dos factos f1, f2 e f3 que o estado concreto s viola."""
    w, c, t = s[:N], s[N : 2 * N], s[2 * N :]
    res = []
    com_t = [i for i in range(N) if t[i]]
    if len(com_t) != 1:
        onde = f": {', '.join(map(str, com_t))}" if com_t else ""
        res.append(f"f1 ({len(com_t)} testemunhos{onde})")
    sem_t = [i for i in range(N) if c[i] and not t[i]]
    if sem_t:
        res.append(f"f2 (na secção crítica sem testemunho: {', '.join(map(str, sem_t))})")
    w_e_c = [i for i in range(N) if w[i] and c[i]]
    if w_e_c:
        res.append(f"f3 (à espera e na secção crítica: {', '.join(map(str, w_e_c))})")
    return res


@app.function
def mostra_traco(S, traco, anota=None):
    """Texto legível de um traço de estados concretos do SFOTS S.

    Cada estado é mostrado com `S.mostra` e, se `anota` for dada, com o texto
    `anota(s)` à direita. Entre estados indicam-se as regras e os processos
    que fazem esse passo, obtidos com a função explícita `sucessores`.
    """
    larg = len(f"X_{len(traco) - 1}:")
    linhas = []
    for j, s in enumerate(traco):
        if j > 0:
            passos = [
                f"{r} {i}"
                for r, i, s2 in sucessores(S.N, traco[j - 1], S.regenera)
                if s2 == s
            ]
            linhas.append(" " * larg + f" --[{', '.join(passos) or '?'}]-->")
        linha = f"{f'X_{j}:':<{larg}} {S.mostra(s)}"
        if anota is not None:
            linha += f"   {anota(s)}"
        linhas.append(linha)
    return "\n".join(linhas)


@app.cell
def _(S3):
    _N = S3.N
    _ac = acessiveis(_N)

    def _anota(_s):
        _onde = "acessível" if _s in _ac else "inacessível"
        _v = factos_violados(_N, _s)
        return f"{_onde}; viola {', '.join(_v)}" if _v else _onde

    _blocos = [
        f"N = {_N}: {len(_ac)} estados acessíveis em {2 ** (3 * _N)}\n"
        "legenda: I inativo, W à espera, C na secção crítica, "
        "! à espera e na secção crítica, * tem o testemunho"
    ]
    for _k in (1, 2, 3):
        _r = k_inducao(S3, _k, simples=True)
        _ce = _r["contraexemplo"]
        assert _r["base"] == "ok", _r
        assert _r["passo"] == "falha", _r
        assert len(set(_ce)) == _k + 1  # os k+1 estados são distintos
        assert sum(_ce[_k][_N : 2 * _N]) >= 2  # o último é de erro
        assert not any(_s in _ac for _s in _ce)  # nenhum é acessível
        # todos (em particular o primeiro) violam f1 ou f2
        assert all(
            any(_f[:2] in ("f1", "f2") for _f in factos_violados(_N, _s))
            for _s in _ce
        )
        _blocos.append(f"k = {_k}:\n" + mostra_traco(S3, _ce, _anota))
    mo.md("```text\n" + "\n\n".join(_blocos) + "\n```")


@app.cell
def _():
    mo.md(r"""
    ### Porque é que os contra-exemplos não são acessíveis

    **Os três factos valem em todos os estados acessíveis.** Valem em
    $\mathsf{I}$, onde só $t_0$ é verdadeiro e nenhum processo está à espera ou
    na secção crítica. Falta ver que cada regra os preserva; por indução no
    comprimento do traço, valem então em todos os estados acessíveis.

    - **f3** — *pedir* só se aplica a um processo inativo e põe $w_i$ sem
      $c_i$; *entrar* troca $w_i$ por $c_i$; *sair* apaga $c_i$; *passar* não
      mexe em $w$ nem em $c$. Nenhuma regra cria $w_i \land c_i$, pelo que f3
      é preservado por si só.
    - **f2** — só *entrar* põe $c_i$, e exige $t_i$, que se mantém. Só *sair* e
      *passar* tiram o testemunho a $i$: *sair* apaga ao mesmo tempo $c_i$ e
      *passar* exige $i$ inativo. O testemunho que $i+1$ ganha não viola nada.
      Também f2 é preservado por si só.
    - **f1** — *pedir* e *entrar* não mexem nos testemunhos. *passar* exige
      $t_i$, que por f1 é o único testemunho, e move-o para $i+1$. Já *sair*
      só exige $c_i$: com f1 sozinho, o testemunho poderia estar noutro
      processo $j \ne i+1$ (o que é possível com $N \ge 3$), e *sair* criaria
      um segundo testemunho em $i+1$. É aqui que **f1 depende de f2**: como
      $c_i \to t_i$, o único testemunho está em $i$ e é ele que passa para
      $i+1$. Assim, com $N \ge 3$, f1 não é indutivo sozinho, mas
      $f1 \land f2$ é. (Com $N = 2$, o outro processo é sempre $i+1$ e o
      testemunho criado junta-se ao que já lá estava.)

    Além disso, $f1 \land f2$ implica a segurança: dois processos na secção
    crítica teriam ambos o testemunho (f2), o que dá dois testemunhos, contra
    f1. f3 também é invariante, mas não é necessário para a segurança.

    **Nenhum estado do contra-exemplo pode ser acessível.** O contra-exemplo é
    uma cadeia $\mathsf{X}_0 \to \dots \to \mathsf{X}_k$ de transições de
    $\mathsf{T}$ que acaba num estado de erro. O conjunto dos estados
    acessíveis é fechado para $\mathsf{T}$: se algum $\mathsf{X}_j$ fosse
    acessível, $\mathsf{X}_k$ também seria. Mas $\mathsf{X}_k$ viola
    $\neg\mathsf{E}$, logo viola $f1 \land f2$, que vale em todos os estados
    acessíveis. Pelo mesmo motivo, como $f1 \land f2$ é preservado por
    $\mathsf{T}$, se algum $\mathsf{X}_j$ satisfizesse $f1 \land f2$ também
    $\mathsf{X}_k$ o satisfaria. Por isso, **todos** os estados do
    contra-exemplo, e em particular o primeiro, violam f1 ou f2, como
    confirmam as anotações e os `assert` acima.

    **Porque é que o passo indutivo não os exclui.** O passo não menciona
    $\mathsf{I}$: só exige que $\mathsf{X}_0,\dots,\mathsf{X}_{k-1}$ satisfaçam
    $\neg\mathsf{E}$ e estejam ligados por $\mathsf{T}$. Ora $\neg\mathsf{E}$
    só proíbe dois processos na secção crítica *agora*: não diz nada sobre
    quantos testemunhos há nem sobre quem os tem. Um estado com dois
    testemunhos, ou com um processo na secção crítica sem testemunho, não tem
    erro e é, para o solver, tão bom ponto de partida como um estado
    acessível. A partir dele, o erro está a poucas transições de distância
    (*pedir*, *entrar*) e todos os estados intermédios continuam sem erro.
    Aumentar $k$ só obriga a cadeia a ser mais comprida antes do erro, e há
    estados inacessíveis sem erro em número suficiente para formar cadeias
    simples longas (o passo falha com traços simples até $k = 40$ para
    $N = 3$). $\neg\mathsf{E}$ é consequência de $f1 \land f2$, mas não é
    indutivo; a solução é reforçar a propriedade com $f1 \land f2$, que já é
    indutivo com $k = 1$.
    """)


@app.cell
def _():
    _ks = (1, 2, 3, 4, 5, 6, 8, 10, 20)
    _linhas = []
    for _N in (2, 3, 4):
        _S = anel(_N)
        for _simples in (False, True):
            _celulas = []
            for _k in _ks:
                _r = k_inducao(_S, _k, _simples)
                assert _r["base"] == "ok", (_N, _simples, _k)
                _celulas.append("✓" if _r["passo"] == "ok" else "✗")
            _linhas.append(
                f"| {_N} | {'sim' if _simples else 'não'} | "
                + " | ".join(_celulas)
                + " |"
            )
    mo.md(
        "### A $k$-indução para $N = 2, 3, 4$\n\n"
        "O caso base passa sempre (confirmado com `assert`). Cada célula indica "
        "se o passo indutivo passa (✓) ou falha (✗).\n\n"
        "| $N$ | traços simples | "
        + " | ".join(f"$k = {_k}$" for _k in _ks)
        + " |\n|---|---|"
        + "---|" * len(_ks)
        + "\n"
        + "\n".join(_linhas)
    )


@app.cell
def _():
    mo.md(r"""
    ### Até onde seria preciso ir com $k$?

    Com $N = 2$ o passo passa a partir de $k = 5$; com $N = 3$ e $N = 4$
    falha em toda a tabela. Para perceber porquê, olha-se para o grafo
    explícito dos $2^{3N}$ estados, acessíveis ou não, e para o conjunto
    $\mathcal{B}$ dos estados sem erro a partir dos quais se chega ao erro
    passando apenas por estados sem erro:

    $$\mathcal{B} = \{\, s_0 \;:\; \text{existe } s_0 \to s_1 \to \dots \to s_m,\
    m \ge 1,\ \text{com } s_0,\dots,s_{m-1} \models \neg\mathsf{E} \text{ e }
    s_m \models \mathsf{E} \,\}$$

    $\mathcal{B}$ calcula-se recuando em largura a partir dos estados de erro,
    sempre por predecessores sem erro.

    Num contra-exemplo ao passo, $\mathsf{X}_0,\dots,\mathsf{X}_{k-1}$ estão
    todos em $\mathcal{B}$: cada um chega ao erro $\mathsf{X}_k$ pelo resto da
    cadeia. Reciprocamente, todo o estado de $\mathcal{B}$ tem um sucessor de
    erro ou um sucessor em $\mathcal{B}$, pelo que uma cadeia de $k$ estados
    em $\mathcal{B}$ se prolonga dentro de $\mathcal{B}$ até um estado com um
    sucessor de erro. Os últimos $k$ estados da cadeia prolongada, seguidos
    desse erro, são um contra-exemplo. Logo, **o passo indutivo sem traços
    simples falha para $k$ se e só se $\mathcal{B}$ contém uma cadeia de $k$
    estados**. Há dois casos:

    - **$\mathcal{B}$ sem ciclos.** As cadeias em $\mathcal{B}$ são caminhos
      simples, com comprimento limitado. Se a maior tiver $L$ estados, o passo
      falha para $k \le L$ e passa a partir de $k = L + 1$. Sem ciclos, as
      cadeias já são traços simples, pelo que a opção `simples` não muda nada.
    - **$\mathcal{B}$ com ciclos.** Dando voltas a um ciclo obtêm-se cadeias
      tão compridas quanto se queira, e o passo sem traços simples falha para
      **todo** o $k$. Com traços simples, o passo falha enquanto houver em
      $\mathcal{B}$ um caminho simples de $k$ estados que acabe num estado com
      sucessor de erro. Isso garante que passa com $k = |\mathcal{B}| + 1$,
      mas o maior caminho simples é difícil de calcular e, como se viu com
      $N = 3$, pode obrigar a ir muito longe.

    Como o sistema é seguro, nenhum estado de $\mathcal{B}$ é acessível: um
    estado acessível em $\mathcal{B}$ daria um traço de erro real.

    `analise_explicita(N)` constrói, em Python puro, os sucessores e os
    predecessores de todos os estados do anel seguro e calcula $\mathcal{B}$.
    Depois aplica a ordenação topológica de Kahn ao subgrafo induzido por
    $\mathcal{B}$. Se todos os estados ficarem ordenados, não há ciclos e a
    maior cadeia calcula-se por programação dinâmica pela ordem topológica.
    Se sobrarem estados, cada um deles tem um predecessor também por ordenar;
    recuando por esses predecessores acaba por se repetir um estado, o que
    dá um ciclo explícito.
    """)


@app.function
def analise_explicita(N):
    """Análise do grafo explícito dos 2^(3N) estados do anel seguro.

    Calcula o conjunto B dos estados sem erro a partir dos quais se chega ao
    erro só por estados sem erro, e devolve um ciclo de B (lista de estados,
    pela ordem das transições) ou, se B não tiver ciclos, o número de estados
    da maior cadeia em B.
    """
    todos = list(itertools.product((False, True), repeat=3 * N))
    suc = {s: [s2 for _, _, s2 in sucessores(N, s)] for s in todos}
    pred = {s: [] for s in todos}
    for s in todos:
        for s2 in suc[s]:
            pred[s2].append(s)

    def erro(s):
        return sum(s[N : 2 * N]) >= 2

    # B: recuo em largura a partir dos erros, só por predecessores sem erro
    B = set()
    fila = deque(s for s in todos if erro(s))
    while fila:
        s = fila.popleft()
        for p in pred[s]:
            if not erro(p) and p not in B:
                B.add(p)
                fila.append(p)

    # ordenação topológica de Kahn no subgrafo induzido por B
    grau = {s: sum(p in B for p in pred[s]) for s in B}
    fila = deque(s for s in B if grau[s] == 0)
    ordem = []
    while fila:
        s = fila.popleft()
        ordem.append(s)
        for s2 in suc[s]:
            if s2 in B:
                grau[s2] -= 1
                if grau[s2] == 0:
                    fila.append(s2)

    resto = B - set(ordem)
    ciclo, maior_cadeia = None, None
    if resto:
        # cada estado do resto tem um predecessor no resto: recua até repetir
        s = min(resto)
        pos, caminho = {}, []
        while s not in pos:
            pos[s] = len(caminho)
            caminho.append(s)
            s = next(p for p in pred[s] if p in resto)
        ciclo = caminho[pos[s] :][::-1]  # recuou-se, logo inverte-se
    else:
        # cadeia[s]: número de estados da maior cadeia em B que acaba em s
        cadeia = {}
        for s in ordem:
            cadeia[s] = 1 + max((cadeia[p] for p in pred[s] if p in B), default=0)
        maior_cadeia = max(cadeia.values(), default=0)

    return {
        "N": N,
        "estados": len(todos),
        "bacia": B,
        "ciclo": ciclo,
        "maior_cadeia": maior_cadeia,
    }


@app.cell
def _(S3):
    _linhas = []
    _acs = {}
    _ciclos = {}
    for _N in (2, 3, 4):
        _A = analise_explicita(_N)
        _ac = _acs[_N] = acessiveis(_N)
        _B, _ciclo, _L = _A["bacia"], _A["ciclo"], _A["maior_cadeia"]
        assert all(not factos_violados(_N, _s) for _s in _ac)  # f1-f3 nos acessíveis
        assert not (_B & _ac.keys())  # nenhum estado de B é acessível
        if _ciclo is not None:
            # o ciclo é mesmo um ciclo de transições dentro de B
            assert set(_ciclo) <= _B
            for _a, _b in zip(_ciclo, _ciclo[1:] + _ciclo[:1]):
                assert any(_s2 == _b for _, _, _s2 in sucessores(_N, _a))
            _ciclos[_N] = _ciclo
        if _N == 2:
            # sem ciclos: o Z3 falha com k = L e prova com k = L + 1
            assert _ciclo is None
            _S = anel(_N)
            for _simples in (False, True):
                assert k_inducao(_S, _L, _simples)["passo"] == "falha"
                assert k_inducao(_S, _L + 1, _simples)["resultado"] == "provado"
            _z3 = f"falha com $k = {_L}$, prova com $k = {_L + 1}$ ✓"
        else:
            _z3 = "—"
        _linhas.append(
            f"| {_N} | {_A['estados']} | {len(_ac)} | ✓ | {len(_B)} | ∅ ✓ | "
            + (f"sim ({len(_ciclo)} estados)" if _ciclo else "não")
            + f" | {'∞' if _ciclo else _L} | {'∞' if _ciclo else _L + 1} | {_z3} |"
        )

    def _anota(_s):
        _onde = "acessível" if _s in _acs[3] else "inacessível"
        _v = factos_violados(3, _s)
        return f"{_onde}; viola {', '.join(_v)}" if _v else _onde

    _c3 = _ciclos[3]
    mo.vstack(
        [
            mo.md(
                "| $N$ | estados | acessíveis | f1–f3 nos acessíveis | "
                "$\\lvert\\mathcal{B}\\rvert$ | $\\mathcal{B}\\,\\cap$ acessíveis | "
                "ciclo em $\\mathcal{B}$ | maior cadeia em $\\mathcal{B}$ | "
                "$k$ mínimo sem traços simples | confirmação no Z3 |\n"
                "|---|---|---|---|---|---|---|---|---|---|\n" + "\n".join(_linhas)
            ),
            mo.md(
                f"Ciclo inacessível em $\\mathcal{{B}}$ para $N = 3$ "
                f"({len(_c3)} estados; o último passo volta a $X_0$):\n\n"
                "```text\n" + mostra_traco(S3, _c3 + _c3[:1], _anota) + "\n```"
            ),
        ]
    )


@app.cell
def _():
    mo.md(r"""
    ### Conclusões da alínea 2

    - **$N = 2$.** $\mathcal{B}$ não tem ciclos e a maior cadeia tem 4
      estados. O passo indutivo falha até $k = 4$ e $k = 5$ chega para provar
      a segurança, com ou sem traços simples.
    - **$N \ge 3$.** $\mathcal{B}$ tem ciclos inacessíveis, como o dos dois
      testemunhos a circular com *passar*. Sem traços simples, o passo falha
      para **todo** o $k$: o solver dá as voltas que quiser ao ciclo antes de
      seguir para o erro. Com traços simples a $k$-indução acaba por terminar,
      mas só com um $k$ enorme, porque o passo tem de esgotar todos os caminhos
      simples longos na zona inacessível. Essa zona é muito maior do que a
      acessível ($|\mathcal{B}| = 176$ contra 36 estados acessíveis, para
      $N = 3$). Para $N = 3$ o menor $k$ é **49**, mais do que o número de
      estados acessíveis, e os últimos testes demoram minutos (ver o botão
      abaixo). Com $N = 4$, em que $|\mathcal{B}| = 1072$, seria ainda pior.

    O $k$ necessário não depende dos estados acessíveis, mas dos caminhos
    pelos estados inacessíveis sem erro que o passo indutivo não consegue
    excluir. Por isso, para $N \ge 3$, a $k$-indução sobre $\neg\mathsf{E}$
    não é uma forma prática de provar a segurança. É preciso reforçar a
    propriedade com um invariante como $f1 \land f2$, que já é indutivo com
    $k = 1$, ou usar algoritmos que descobrem esse invariante sozinhos, como
    o PDR e o algoritmo de interpolantes da alínea 3.
    """)


@app.cell
def _():
    botao_k_simples = mo.ui.run_button(
        label="Procurar o menor k com traços simples (N = 3)",
        tooltip="Demora alguns minutos",
    )
    botao_k_simples
    return (botao_k_simples,)


@app.cell
def _(S3, botao_k_simples):
    mo.stop(
        not botao_k_simples.value,
        mo.md(
            "*Carrega no botão para correr a procura. Os últimos valores "
            "de $k$ demoram minutos.*"
        ),
    )
    _t0 = time.perf_counter()
    _k = 1
    with mo.status.spinner(title="k-indução com traços simples, N = 3") as _sp:
        while k_inducao(S3, _k, simples=True)["passo"] == "falha":
            _k += 1
            _sp.update(subtitle=f"a testar k = {_k}")
    _t = time.perf_counter() - _t0
    mo.md(
        f"Com $N = 3$ e traços simples, o menor $k$ em que o passo indutivo "
        f"passa é **$k = {_k}$** (procura de $k = 1$ até {_k} em {_t:.0f} s), "
        f"para {len(acessiveis(3))} estados acessíveis."
    )


if __name__ == "__main__":
    app.run()
