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

    # CFA e PDR de pdr_lia.py (repositório LC, sem alterações). O ficheiro é um
    # notebook marimo; app.run() corre-o e devolve as definições das células.
    from pdr_lia import app as _app_pdr

    _, _defs_pdr = _app_pdr.run()
    CFA, PDR = _defs_pdr["CFA"], _defs_pdr["PDR"]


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

    def explica(self, s0, s1):
        """Os pares (regra, processo) cujo passo tau leva o estado concreto s0
        a s1 (lista vazia se (s0, s1) não satisfaz T)."""
        concretos = [
            (x, z3.BoolVal(v)) for x, v in zip(self.X + self.Xp, tuple(s0) + tuple(s1))
        ]
        return [
            (regra, i)
            for regra, i, tau in self.transicoes(self.X, self.Xp)
            if z3.is_true(z3.simplify(z3.substitute(tau, *concretos)))
        ]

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


@app.cell
def _():
    mo.md(r"""
    ## Alínea 3 — PDR e interpolantes (R3)

    Registo da conversa com o assistente: [`public/chat_images/pdr-interpolants.png`](public/chat_images/pdr-interpolants.png)

    ### Verificação independente: `e_invariante`

    `e_invariante(S, inv)` recebe uma fórmula `inv` sobre `S.X`, obtém
    $\mathsf{inv}'$ com `S.renomeia(inv, S.X, S.Xp)` e verifica, só com o Z3
    e sem recorrer a nenhum dos algoritmos, que as três fórmulas seguintes são
    insatisfazíveis:

    | chave | fórmula | `unsat` significa que |
    |---|---|---|
    | `inicial` | $\mathsf{I}\land\neg\mathsf{inv}$ | todos os estados iniciais satisfazem $\mathsf{inv}$ |
    | `indutivo` | $\mathsf{inv}\land\mathsf{T}\land\neg\mathsf{inv}'$ | $\mathsf{T}$ preserva $\mathsf{inv}$ |
    | `seguro` | $\mathsf{inv}\land\mathsf{E}$ | nenhum estado de erro satisfaz $\mathsf{inv}$ |

    Devolve um dicionário com estas chaves, a `True` quando o teste dá `unsat`
    (`sat` e `unknown` contam como falha). `inv` é um invariante indutivo que
    separa $\mathsf{I}$ de $\mathsf{E}$ se os três forem `True`. Com $N = 3$,
    $f1 \land f2$ passa os três testes e $\neg\mathsf{E}$ só falha o
    `indutivo`, como se viu na alínea 2.
    """)


@app.function
def e_invariante(S, inv):
    """Verifica se `inv` (fórmula sobre S.X) é um invariante indutivo que
    separa I de E: I ∧ ¬inv, inv ∧ T ∧ ¬inv' e inv ∧ E têm de ser unsat.

    Devolve {"inicial", "indutivo", "seguro"} -> True se o teste deu unsat.
    """
    invp = S.renomeia(inv, S.X, S.Xp)
    testes = {
        "inicial": z3.And(S.I, z3.Not(inv)),
        "indutivo": z3.And(inv, S.T, z3.Not(invp)),
        "seguro": z3.And(inv, S.E),
    }
    res = {}
    for nome, f in testes.items():
        s = z3.Solver()
        s.add(f)
        res[nome] = s.check() == z3.unsat
    return res


@app.cell
def _(S3):
    _X, _N = S3.X, S3.N
    _ts = [S3.t(_X, _i) for _i in range(_N)]
    # f1: exatamente um testemunho; f2: quem está na secção crítica tem o testemunho
    _f1 = z3.And(
        [z3.Or(_ts)]
        + [z3.Not(z3.And(_a, _b)) for _a, _b in itertools.combinations(_ts, 2)]
    )
    _f2 = z3.And([z3.Implies(S3.c(_X, _i), S3.t(_X, _i)) for _i in range(_N)])
    _res = {
        "f1 ∧ f2": e_invariante(S3, z3.And(_f1, _f2)),
        "¬E": e_invariante(S3, z3.Not(S3.E)),
    }
    assert all(_res["f1 ∧ f2"].values())
    assert _res["¬E"] == {"inicial": True, "indutivo": False, "seguro": True}

    def _marca(_ok):
        return "✓" if _ok else "✗"

    mo.md(
        f"Com $N = {_N}$ (✓ = `unsat`, ✗ = `sat`):\n\n"
        "| $\\mathsf{inv}$ | $\\mathsf{I}\\land\\neg\\mathsf{inv}$ | "
        "$\\mathsf{inv}\\land\\mathsf{T}\\land\\neg\\mathsf{inv}'$ | "
        "$\\mathsf{inv}\\land\\mathsf{E}$ | invariante |\n"
        "|---|---|---|---|---|\n"
        + "\n".join(
            f"| {_nome} | {_marca(_r['inicial'])} | {_marca(_r['indutivo'])} | "
            f"{_marca(_r['seguro'])} | {'sim' if all(_r.values()) else 'não'} |"
            for _nome, _r in _res.items()
        )
    )


@app.cell
def _():
    mo.md(r"""
    ### PDR com `pdr_lia.py`

    O `pdr_lia.py` do repositório LC está copiado, sem alterações, para
    `TP3.1/pdr_lia.py`. É um notebook marimo, com `CFA` e `PDR` definidas dentro
    de células. Por isso, no `setup`, corre-se esse notebook com `app.run()`,
    que devolve as definições das células, e usam-se `CFA` e `PDR` tal como
    estão.

    **Tradução `para_cfa(S)`.** O CFA tem uma variável inteira por cada
    variável de `S.nomes`, com o mesmo nome. Cada booleano $b$ passa a um
    inteiro $x$, com $b \equiv x = 1$, e as condições de moldura $b' = b$
    passam a $x' = x$, que o MBP elimina diretamente. Os ramos, com
    $D(\mathsf{X}') \equiv \bigwedge_{x} 0 \le x' \le 1$, são:

    | ramo | $\tau(\mathsf{X},\mathsf{X}')$ |
    |---|---|
    | `system → do` | $\mathsf{I}(\mathsf{X}') \land D(\mathsf{X}')$ |
    | `do → do` | $\mathsf{T}(\mathsf{X},\mathsf{X}') \land D(\mathsf{X}')$ |
    | `do → error` | $\mathsf{E}(\mathsf{X}) \land \mathsf{X}' = \mathsf{X} \land D(\mathsf{X}')$ |

    Todos os ramos escrevem em $\mathsf{X}'$ e todos levam $D$. Assim, os
    estados que chegam a `do` estão todos em $\{0,1\}^{3N}$ e correspondem um a
    um aos do SFOTS. O CFA chega a `error` se e só se o SFOTS chega a
    $\mathsf{E}$, e o modelo de $P_{\mathsf{do}}$ é um invariante do SFOTS.
    Sem $D$ em `do → do` o PDR também converge, mas cada estado do SFOTS passa
    a ter infinitas representações (qualquer $x \ne 1$ representa $b$ falso), e
    o PDR fica mais lento (com $N = 3$, mais do dobro do tempo).

    **`pdr_mc(S)`.** Corre `PDR(para_cfa(S))`. `sat` (as CHCs têm modelo) dá
    `safe`, e o modelo de `do` é o invariante; `unsat` dá `unsafe`. Para voltar
    aos booleanos, cada $x$ passa a `If(b, 1, 0)`. Com as constantes à direita
    (`arith_lhs`), a opção `pull_cheap_ite` do `simplify` reescreve
    `If(b, 1, 0) >= 1` como $b$. O resultado é um dicionário com `resultado`,
    `invariante`, `frames` ($N$ do PDR), `dimensao` (número de lemas de `do`
    no frame do ponto fixo) e `tempo` (só o PDR).

    **`simplifica(f)`.** O invariante que sai do PDR é equivalente mas pouco
    legível: os cubos do MBP trazem disjunções e ramos contraditórios.
    `simplifica` reescreve-o como conjunção de cláusulas $\neg\mathit{cubo}$,
    à maneira dos lemas do PDR. Para cada conjunto $c$, enumera os cubos que
    $c$ exclui e generaliza cada um, tirando literais enquanto o cubo continuar
    incompatível com $f$. No fim, tira as cláusulas implicadas pelas restantes.
    A fórmula obtida é equivalente a $f$: cada cláusula é implicada por $f$, e
    os cubos generalizados cobrem tudo o que $f$ exclui.
    """)


@app.function
def para_cfa(S):
    """Tradução do SFOTS S para um CFA de pdr_lia.py (system -> do -> error).

    Cada booleano b passa a um inteiro x com o mesmo nome, com b ≡ x = 1, e as
    igualdades b' = b passam a x' = x. Todos os ramos levam 0 <= x' <= 1.
    """
    Xi = [z3.Int(n) for n in S.nomes]
    Xpi = [z3.Int(n + "'") for n in S.nomes]
    inteiro = {b.get_id(): x for b, x in zip(S.X + S.Xp, Xi + Xpi)}

    def lia(f):
        if f.get_id() in inteiro:
            return inteiro[f.get_id()] == 1
        if z3.is_eq(f) and all(a.get_id() in inteiro for a in f.children()):
            return inteiro[f.arg(0).get_id()] == inteiro[f.arg(1).get_id()]
        if f.num_args() == 0:
            return f  # True ou False
        return f.decl()(*[lia(a) for a in f.children()])

    dominio = z3.And([z3.And(0 <= x, x <= 1) for x in Xpi])
    copia = z3.And([xp == x for x, xp in zip(Xi, Xpi)])
    ramos = {
        ("system", "do"): z3.And(lia(S.init(S.Xp)), dominio),
        ("do", "do"): z3.And(lia(S.T), dominio),
        ("do", "error"): z3.And(lia(S.E), copia, dominio),
    }
    return CFA(S.nomes, ramos, repr(S))


@app.function
def variaveis(f):
    """Variáveis livres (constantes não interpretadas) de f, pela ordem em que
    aparecem; desce também pelo corpo dos quantificadores."""
    vs, vistos = {}, set()

    def visita(e):
        if e.get_id() in vistos:
            return
        vistos.add(e.get_id())
        if z3.is_const(e) and e.decl().kind() == z3.Z3_OP_UNINTERPRETED:
            vs[e.get_id()] = e
        for a in e.children():
            visita(a)

    visita(f)
    return list(vs.values())


@app.function
def simplifica(f):
    """Fórmula booleana equivalente a f, escrita como conjunção de cláusulas ¬cubo.

    Para cada conjunto c de f enumeram-se os cubos que c exclui (modelos de ¬c
    sobre as variáveis de c). Cada cubo perde os literais que pode perder sem
    deixar de ser incompatível com f, e é bloqueado inteiro. No fim tiram-se as
    cláusulas implicadas pelas restantes.
    """
    f = z3.simplify(f)

    def incompativel(cubo):  # f ∧ cubo unsat, isto é, f → ¬cubo
        s = z3.Solver()
        s.add(f, *cubo)
        return s.check() == z3.unsat

    cubos = []
    for c in f.children() if z3.is_and(f) else [f]:
        vs = variaveis(c)
        s = z3.Solver()
        s.add(z3.Not(c))
        while s.check() == z3.sat:
            m = s.model()
            cubo = [v if z3.is_true(m.eval(v, model_completion=True)) else z3.Not(v) for v in vs]
            j = 0
            while j < len(cubo):
                if incompativel(cubo[:j] + cubo[j + 1 :]):
                    del cubo[j]
                else:
                    j += 1
            cubos.append(cubo)
            s.add(z3.Not(z3.And(cubo)))

    # cubos sem repetições, com os literais por ordem do nome da variável,
    # dos mais curtos para os mais longos
    def nome(lit):
        return str(lit.arg(0) if z3.is_not(lit) else lit)

    unicos = {frozenset(map(str, cb)): sorted(cb, key=nome) for cb in cubos}
    cubos = sorted(unicos.values(), key=lambda cb: (len(cb), [nome(l) for l in cb]))
    cl = [z3.simplify(z3.Not(z3.And(cb))) for cb in cubos]
    k = len(cl) - 1
    while k >= 0:  # tira as implicadas pelas restantes, começando pelas mais longas
        s = z3.Solver()
        s.add(cl[:k] + cl[k + 1 :])
        s.add(z3.Not(cl[k]))
        if s.check() == z3.unsat:
            del cl[k]
        k -= 1
    if not cl:
        return z3.BoolVal(True)
    return cl[0] if len(cl) == 1 else z3.And(cl)


@app.function
def pdr_mc(S, max_N=20, max_passos=10_000):
    """Segurança do SFOTS S com o PDR de pdr_lia.py, sobre o CFA de para_cfa.

    Devolve um dicionário com `resultado` ("safe", "unsafe" ou "unknown"),
    `invariante` (fórmula simplificada sobre S.X, ou None), `frames` (N do
    PDR), `dimensao` (número de lemas do invariante, ou None) e `tempo` (s).
    """
    C = para_cfa(S)
    pdr = PDR(C, max_N=max_N, max_passos=max_passos)
    t0 = time.perf_counter()
    r, testemunha = pdr.resolve()
    tempo = time.perf_counter() - t0
    resultado = {"sat": "safe", "unsat": "unsafe"}.get(r, "unknown")
    invariante = dimensao = None
    if resultado == "safe":
        # propaga() parou no primeiro nível i sem lemas; o modelo é F_{i+1}
        i = 1
        while any(k == i for l in C.locais for _, k in pdr.lemas[l]):
            i += 1
        dimensao = sum(1 for _, k in pdr.lemas["do"] if k > i)
        # de volta aos booleanos: x -> If(b, 1, 0), com as constantes à direita
        # para que pull_cheap_ite reescreva If(b, 1, 0) >= 1 como b
        f = z3.simplify(testemunha["do"], arith_lhs=True)
        f = z3.substitute(
            f, *[(x, z3.If(b, z3.IntVal(1), z3.IntVal(0))) for x, b in zip(C.X, S.X)]
        )
        invariante = simplifica(z3.simplify(f, pull_cheap_ite=True))
    return {
        "resultado": resultado,
        "invariante": invariante,
        "frames": pdr.N,
        "dimensao": dimensao,
        "tempo": tempo,
    }


@app.cell
def _():
    mo.md(r"""
    #### Validação do PDR para $N = 2, 3$

    Para cada $N$ confirma-se com `assert` que:
    - o resultado coincide com a pesquisa em largura `acessiveis(N)`: `safe`,
      porque nenhum estado acessível tem dois processos na secção crítica;
    - o invariante passa os três testes de `e_invariante`;
    - todos os estados acessíveis satisfazem o invariante.

    A coluna "estados ⊨ inv" conta, por enumeração, os estados que satisfazem
    o invariante. São pelo menos os acessíveis, e mais se o invariante for uma
    sobre-aproximação. Os modelos que o Z3 devolve dependem do seu estado
    interno, por isso o número de frames e de lemas pode mudar de uma execução
    para outra. Os `assert` só verificam propriedades que não dependem disso.
    """)


@app.cell
def _():
    res_pdr = {}
    _linhas, _textos = [], []
    for _N in (2, 3):
        _S = anel(_N)
        _r = res_pdr[_N] = pdr_mc(_S)
        _ac = acessiveis(_N)
        _erro_acessivel = any(sum(_s[_N : 2 * _N]) >= 2 for _s in _ac)
        assert _r["resultado"] == ("unsafe" if _erro_acessivel else "safe"), _r
        _inv = _r["invariante"]
        assert all(e_invariante(_S, _inv).values()), (_N, _inv)
        _sat = modelos(_inv, _S.X)
        assert set(_ac) <= _sat
        _cl = _inv.children() if z3.is_and(_inv) else [_inv]
        _linhas.append(
            f"| {_N} | {_r['resultado']} | {_r['frames']} | {_r['dimensao']} | "
            f"{len(_cl)} | {len(_ac)} | {len(_sat)} | {_r['tempo']:.1f} s |"
        )
        _textos.append(
            f"N = {_N} ({len(_cl)} cláusulas):\n" + "\n".join(f"  {_c}" for _c in _cl)
        )
    mo.vstack(
        [
            mo.md(
                "| $N$ | resultado | frames | lemas | cláusulas (simplificado) | "
                "acessíveis | estados ⊨ inv | tempo do PDR |\n"
                "|---|---|---|---|---|---|---|---|\n" + "\n".join(_linhas)
            ),
            mo.md(
                "Invariantes do PDR, já sobre os booleanos e simplificados:\n\n"
                "```text\n" + "\n\n".join(_textos) + "\n```"
            ),
        ]
    )
    return (res_pdr,)


@app.cell
def _():
    mo.md(r"""
    ### Interpolantes e invariantes

    **`interpolate(A, B)`.** É o Exemplo C da 3ª parte. O interpolante é um
    predicado $\mathit{Itp}$ sobre as variáveis comuns a $A$ e $B$, definido
    pelas CHCs $\forall\cdot A \to \mathit{Itp}$ e
    $\forall\cdot \mathit{Itp} \land B \to \bot$, que se dão ao Spacer
    (`SolverFor("HORN")`). Neste problema, o modelo de $\mathit{Itp}$ vem
    muitas vezes com quantificadores. Como o domínio é finito, eliminam-se com
    a tática `qe` antes de reutilizar o interpolante. Devolve `None` se $A \land B$ for satisfazível (o Spacer
    responde `unsat`).

    **`itp_mc(S)`.** É o algoritmo da 1ª parte do Capítulo 4, com
    $Q_{n,m} \equiv R_n \land (\mathsf{X}_n = \mathsf{Y}_m) \land U_m$:

    1. se $Q_{n,m}$ é satisfazível: `unsafe`, com o par $(n,m)$;
    2. $C \leftarrow$ `interpolate`$(R_n \land \mathsf{X}_n = \mathsf{Y}_m,\ U_m)$,
       escrito sobre `S.X`;
    3. se $C \land \mathsf{T} \land \neg C'$ é `unsat`: `safe`, com $C$;
    4. **rotina do majorante**: $M \leftarrow C$ e, até `max_maj` vezes,
       $C^* \leftarrow$ `interpolate`$(M(\mathsf{X}_n) \land \mathsf{T}(\mathsf{X}_n,\mathsf{Y}_m),\ U_m)$.
       A rotina falha se $M(\mathsf{X}_n) \land \mathsf{T} \land U_m$ for
       satisfazível. Se $C^* \to M$, então $M$ é invariante: `safe`, com $M$.
       Senão, $M \leftarrow M \lor C^*$;
    5. senão, incrementa-se $n$ ou $m$ e volta-se a 1.

    **Como se desdobram $R_n$ e $U_m$.** No texto, $R_n$ são os estados
    acessíveis em exatamente $n$ passos e $U_m$ os que chegam a $\mathsf{E}$
    em exatamente $m$ passos. Então, para $n > 0$, o certificado $M$ pode não
    conter $\mathsf{I}$, e para $m > 0$ pode intersetar $\mathsf{E}$, e
    falharia na `e_invariante`. Por isso desdobra-se com
    $\mathsf{T}_\varepsilon \equiv \mathsf{T} \lor \mathsf{X}' = \mathsf{X}$:

    $$R_{n+1} \equiv R_n \land \mathsf{T}_\varepsilon(\mathsf{X}_n,\mathsf{X}_{n+1}),
    \qquad U_{m+1} \equiv U_m \land \mathsf{T}_\varepsilon(\mathsf{Y}_{m+1},\mathsf{Y}_m)$$

    Assim, $R_n$ passa a ser "acessível em $\le n$ passos", que contém
    $\mathsf{I}$, e $U_m$ "chega a $\mathsf{E}$ em $\le m$ passos", que contém
    $\mathsf{E}$. O certificado satisfaz $R_n \to M$, $M \land U_m$ `unsat` e
    $M$ invariante de $\mathsf{T}$, e é por isso diretamente um invariante
    indutivo que separa $\mathsf{I}$ de $\mathsf{E}$. A segurança não muda,
    porque ficar parado não cria estados acessíveis novos. Nos passos 3 e 4
    usa-se o próprio $\mathsf{T}$.

    **Como se incrementam $n$ e $m$.** Os índices alternam, começando por
    $m$: $(0,0) \to (0,1) \to (1,1) \to (1,2) \to \dots$, até `max_pares`
    pares. Aumentar $m$ obriga o interpolante a excluir também os estados a
    $\le m$ passos do erro, que é o que falta a $\neg\mathsf{E}$ para ser
    indutivo (alínea 2). Aumentar $n$ dá mais estados acessíveis de que partir.
    Com $N = 2, 3$ basta o par $(0,1)$; a começar por $n$ seriam precisos três
    pares.

    O resultado é um dicionário com `resultado`, `invariante` (simplificado
    com `simplifica`, sobre `S.X`), `par` (o $(n,m)$ final), `pares` (número
    de pares testados), `dimensao` (número de cláusulas do invariante
    simplificado) e `tempo`.
    """)


@app.function
def interpolate(A, B, timeout=10_000):
    """Interpolante de Craig de (A, B) pelo Spacer, por redução a CHCs (Cap. 4, 3ª parte).

    Devolve o interpolante sem quantificadores (tática qe), sobre as variáveis
    comuns, ou None se A ∧ B for satisfazível. Levanta RuntimeError se o
    Spacer não responder.
    """
    As, Bs = variaveis(A), variaveis(B)
    em_B = {v.get_id() for v in Bs}
    comuns = sorted((v for v in As if v.get_id() in em_B), key=str)
    Itp = z3.Function("Itp", *[v.sort() for v in comuns], z3.BoolSort())
    C = Itp(*comuns)
    s = z3.SolverFor("HORN")
    s.set("timeout", timeout)
    s.add(z3.ForAll(As, z3.Implies(A, C)))
    s.add(z3.ForAll(Bs, z3.Implies(z3.And(C, B), z3.BoolVal(False))))
    r = s.check()
    if r == z3.unsat:
        return None
    if r != z3.sat:
        raise RuntimeError(f"o Spacer respondeu {r}")
    g = z3.Goal()
    g.add(s.model().eval(C))
    return z3.simplify(z3.Tactic("qe")(g).as_expr())


@app.function
def itp_mc(S, max_pares=30, max_maj=20):
    """Algoritmo de interpolantes e invariantes (Cap. 4, 1ª parte) sobre o SFOTS S.

    R_n e U_m desdobram-se com T ∨ X' = X; n e m alternam, começando por m.
    Devolve um dicionário com `resultado` ("safe", "unsafe" ou "unknown"),
    `invariante` (simplificado, sobre S.X, ou None), `par` (n, m), `pares`
    (número de pares testados), `dimensao` (cláusulas do invariante) e `tempo`.
    """
    Xs, Ys = {}, {}

    def X(i):
        return Xs.setdefault(i, S.estado(f"_x{i}"))

    def Y(j):
        return Ys.setdefault(j, S.estado(f"_y{j}"))

    def iguais(A, B):
        return z3.And([a == b for a, b in zip(A, B)])

    def T_eps(A, B):
        return z3.Or(S.trans(A, B), iguais(A, B))

    def sat(*fs):
        s = z3.Solver()
        s.add(*fs)
        r = s.check()
        if r == z3.unknown:
            raise RuntimeError("o solver respondeu unknown")
        return r == z3.sat

    def fim(resultado, inv, n, m, pares):
        inv = simplifica(inv) if inv is not None else None
        dim = None
        if inv is not None:
            dim = len(inv.children()) if z3.is_and(inv) else 1
        return {
            "resultado": resultado,
            "invariante": inv,
            "par": (n, m),
            "pares": pares,
            "dimensao": dim,
            "tempo": time.perf_counter() - t0,
        }

    t0 = time.perf_counter()
    n = m = 0
    Rn, Um = S.init(X(0)), S.erro(Y(0))
    for pares in range(1, max_pares + 1):
        A = z3.And(Rn, iguais(X(n), Y(m)))
        if sat(A, Um):  # 1. Q_{n,m} satisfazível
            return fim("unsafe", None, n, m, pares)
        C = S.renomeia(interpolate(A, Um), Y(m), S.X)  # 2.
        if not sat(C, S.T, z3.Not(S.renomeia(C, S.X, S.Xp))):  # 3.
            return fim("safe", C, n, m, pares)
        M = C  # 4. rotina do majorante
        for _ in range(max_maj):
            A5 = z3.And(S.renomeia(M, S.X, X(n)), S.trans(X(n), Y(m)))
            if sat(A5, Um):
                break
            Cs = S.renomeia(interpolate(A5, Um), Y(m), S.X)
            if not sat(Cs, z3.Not(M)):
                return fim("safe", M, n, m, pares)
            M = z3.simplify(z3.Or(M, Cs))
        if pares % 2 == 1:  # 5. alterna, começando por m
            Um = z3.And(Um, T_eps(Y(m + 1), Y(m)))
            m += 1
        else:
            Rn = z3.And(Rn, T_eps(X(n), X(n + 1)))
            n += 1
    return fim("unknown", None, n, m, max_pares)


@app.cell
def _():
    mo.md(r"""
    #### Validação de `itp_mc` para $N = 2, 3$ e comparação com o PDR

    Como no PDR, confirma-se com `assert` que o resultado coincide com
    `acessiveis(N)`, que o invariante passa em `e_invariante` e que todos os
    estados acessíveis o satisfazem. Depois compara-se com o invariante do PDR
    da tabela anterior: quantos estados satisfazem cada um, e qual implica qual.
    """)


@app.cell
def _(res_pdr):
    _linhas, _textos = [], []
    for _N in (2, 3):
        _S = anel(_N)
        _r = itp_mc(_S)
        _ac = set(acessiveis(_N))
        _erro_acessivel = any(sum(_s[_N : 2 * _N]) >= 2 for _s in _ac)
        assert _r["resultado"] == ("unsafe" if _erro_acessivel else "safe"), _r
        _inv, _inv_pdr = _r["invariante"], res_pdr[_N]["invariante"]
        assert all(e_invariante(_S, _inv).values()), (_N, _inv)
        _sat, _sat_pdr = modelos(_inv, _S.X), modelos(_inv_pdr, _S.X)
        assert _ac <= _sat and _ac <= _sat_pdr

        def _implica(_f, _g):
            _s = z3.Solver()
            _s.add(_f, z3.Not(_g))
            return _s.check() == z3.unsat

        _i_p, _p_i = _implica(_inv, _inv_pdr), _implica(_inv_pdr, _inv)
        _rel = (
            "equivalentes" if _i_p and _p_i
            else "itp → pdr" if _i_p
            else "pdr → itp" if _p_i
            else "incomparáveis"
        )
        _linhas.append(
            f"| {_N} | {_r['resultado']} | {_r['par']} | {_r['pares']} | "
            f"{_r['dimensao']} | {res_pdr[_N]['dimensao']} lemas | {len(_ac)} | "
            f"{len(_sat)} | {len(_sat_pdr)} | {_rel} | {_r['tempo']:.1f} s |"
        )
        _cl = _inv.children() if z3.is_and(_inv) else [_inv]
        _textos.append(
            f"N = {_N} ({len(_cl)} cláusulas):\n" + "\n".join(f"  {_c}" for _c in _cl)
        )
    mo.vstack(
        [
            mo.md(
                "| $N$ | resultado | $(n,m)$ | pares | cláusulas | PDR | acessíveis | "
                "estados ⊨ inv (itp) | estados ⊨ inv (PDR) | relação | tempo |\n"
                "|---|---|---|---|---|---|---|---|---|---|---|\n" + "\n".join(_linhas)
            ),
            mo.md(
                "Invariantes de `itp_mc`, simplificados:\n\n"
                "```text\n" + "\n\n".join(_textos) + "\n```"
            ),
        ]
    )


@app.cell
def _():
    mo.md(r"""
    ## Alínea 4 — regeneração e BMC (R4)

    Registo da conversa com o assistente: [`public/chat_images/bmc-regeneration.png`](public/chat_images/bmc-regeneration.png)

    `bmc(S, k_max)` procura, para $k = 0, 1, \dots, k_{\max}$, um modelo de

    $$\mathsf{I}(\mathsf{X}_0) \;\land\; \bigwedge_{j<k}\mathsf{T}(\mathsf{X}_j,\mathsf{X}_{j+1})
    \;\land\; \mathsf{E}(\mathsf{X}_k)$$

    num único solver incremental: o prefixo $\mathsf{I} \land \mathsf{T} \land \dots$
    vai crescendo no solver, e $\mathsf{E}(\mathsf{X}_k)$ entra entre `push` e
    `pop`. O primeiro $k$ satisfazível dá o traço de erro mais curto, com $k$
    transições e $k+1$ estados, devolvido como lista de estados concretos
    (`S.valor`). Se nenhum $k \le k_{\max}$ for satisfazível, devolve `None`.

    `valida_traco(S, traco)` confirma, fora do solver do BMC, que o traço é
    mesmo do SFOTS: o primeiro estado satisfaz $\mathsf{I}$, cada par
    consecutivo é explicado por pelo menos um passo $\tau_{r,i}$ e o último
    satisfaz $\mathsf{E}$. `S.explica(s, s')` devolve esses pares
    (regra, processo), que são também os que se mostram em cada passo do traço.
    """)


@app.function
def bmc(S, k_max):
    """BMC (R4): o traço de erro mais curto do SFOTS S, com no máximo k_max
    transições, como lista de estados concretos, ou None se não existir."""
    if k_max < 0:
        raise ValueError("o BMC precisa de k_max >= 0")
    Xs = S.estados(k_max, "bmc")
    solver = z3.Solver()
    solver.add(S.init(Xs[0]))
    for k in range(k_max + 1):
        solver.push()
        solver.add(S.erro(Xs[k]))
        if solver.check() == z3.sat:
            m = solver.model()
            return [S.valor(m, X) for X in Xs[: k + 1]]
        solver.pop()
        if k < k_max:
            solver.add(S.trans(Xs[k], Xs[k + 1]))
    return None


@app.function
def valida_traco(S, traco):
    """Verifica se `traco` (lista de estados concretos) é um traço de erro de S:
    o primeiro estado satisfaz I, cada par consecutivo tem um passo em
    S.explica e o último satisfaz E."""

    def vale(f, s):  # f sobre S.X, avaliada no estado concreto s
        concretos = [(x, z3.BoolVal(v)) for x, v in zip(S.X, s)]
        return z3.is_true(z3.simplify(z3.substitute(f, *concretos)))

    if not traco or any(len(s) != len(S.X) for s in traco):
        return False
    return (
        vale(S.I, traco[0])
        and all(S.explica(a, b) for a, b in zip(traco, traco[1:]))
        and vale(S.E, traco[-1])
    )


@app.cell
def _():
    _linhas, _tracos = [], {}
    for _N in (2, 3):
        _S = anel(_N, regenera=True)
        _ac = acessiveis(_N, regenera=True)
        _erros = [_s for _s in _ac if sum(_s[_N : 2 * _N]) >= 2]
        _esperado = "unsafe" if _erros else "safe"
        assert _esperado == "unsafe", _N

        # PDR e interpolantes coincidem com a pesquisa em largura
        _r_pdr, _r_itp = pdr_mc(_S), itp_mc(_S)
        assert _r_pdr["resultado"] == _esperado, _r_pdr
        assert _r_itp["resultado"] == _esperado, _r_itp

        # distância na BFS: pela ordem de inserção, o predecessor já tem distância
        _dist = {}
        for _s, _p in _ac.items():
            _dist[_s] = 0 if _p is None else _dist[_p[0]] + 1
        _d_bfs = min(_dist[_s] for _s in _erros)

        # BMC: traço válido e tão curto como o da BFS
        _tr = _tracos[_N] = bmc(_S, 10)
        assert _tr is not None and valida_traco(_S, _tr), _N
        assert len(_tr) - 1 == _d_bfs, (_N, len(_tr) - 1, _d_bfs)

        # os passos de S.explica são os da semântica explícita (mostra_traco)
        _passos = [_S.explica(_a, _b) for _a, _b in zip(_tr, _tr[1:])]
        for _a, _b, _p in zip(_tr, _tr[1:], _passos):
            assert set(_p) == {
                (_r, _i) for _r, _i, _s2 in sucessores(_N, _a, True) if _s2 == _b
            }
        # um único regenerar; f1 vale até ele e falha depois; f2 e f3 valem sempre
        _j = [_k for _k, _p in enumerate(_passos) if any(_r == "regenerar" for _r, _ in _p)]
        assert len(_j) == 1, _passos
        for _k, _s in enumerate(_tr):
            _v = {_f[:2] for _f in factos_violados(_N, _s)}
            assert _v == (set() if _k <= _j[0] else {"f1"}), (_N, _k, _v)

        _linhas.append(
            f"| {_N} | {len(_ac)} | {len(_erros)} | {_r_pdr['resultado']} "
            f"({_r_pdr['frames']} frames, {_r_pdr['tempo']:.1f} s) | "
            f"{_r_itp['resultado']} ({_r_itp['par']}, {_r_itp['tempo']:.1f} s) | "
            f"{len(_tr) - 1} | {_d_bfs} | ✓ |"
        )

    def _anota(_s):
        _v = factos_violados(3, _s)
        _txt = f"viola {', '.join(_v)}" if _v else "f1, f2, f3 válidos"
        return _txt + ("; erro" if sum(_s[3:6]) >= 2 else "")

    mo.vstack(
        [
            mo.md(
                "### A variante com regeneração para $N = 2, 3$\n\n"
                "| $N$ | acessíveis | erros acessíveis | PDR | `itp_mc` $(n,m)$ | "
                "BMC (transições) | BFS (transições) | `valida_traco` |\n"
                "|---|---|---|---|---|---|---|---|\n" + "\n".join(_linhas)
            ),
            mo.md(
                "Traço de erro do BMC para $N = 3$ "
                "(I inativo, W à espera, C na secção crítica, * tem o testemunho):\n\n"
                "```text\n" + mostra_traco(anel(3, regenera=True), _tracos[3], _anota)
                + "\n```"
            ),
        ]
    )


@app.cell
def _():
    mo.md(r"""
    ### Porque é que a regeneração torna o anel inseguro

    A guarda de *regenerar*, $w_i \land \neg t_i$, só olha para o próprio
    processo: não distingue um testemunho **perdido** de um testemunho que
    está simplesmente noutro processo. Até ao primeiro *regenerar*, o anel
    comporta-se como a versão segura e, por f1, há exatamente um
    testemunho. Assim, um processo à espera sem testemunho acrescenta um
    segundo testemunho, sem o tirar a ninguém, e **quebra f1**. f2 continua a valer, porque *regenerar* não mexe em $c$ e
    *entrar* continua a exigir $t_i$. Só que f2 sozinho não implica a
    segurança: com dois testemunhos, os dois processos que os têm podem
    *entrar*, e ficam ambos na secção crítica.

    O traço mais curto tem 5 transições, qualquer que seja $N$: dois *pedir* e dois *entrar*
    para pôr dois processos na secção crítica, e pelo menos um *regenerar*,
    porque sem ele $f1 \land f2$ continua invariante e não há erro. Os
    `assert` confirmam, para $N = 2, 3$, que o BMC e a BFS dão esse
    comprimento, que há um único *regenerar*, e que f1 vale até ele e falha
    em todos os estados seguintes, enquanto f2 e f3 valem em todo o traço.
    """)


@app.cell
def _():
    mo.md(r"""
    ## Alínea 5 — comparação (R5)

    Registo da conversa com o assistente: [`public/chat_images/comparison.png`](public/chat_images/comparison.png)

    **`spacer_mc(S)`.** O SFOTS passa diretamente a CHCs sobre um predicado
    $\mathsf{inv}(\mathsf{X})$, com um argumento booleano por variável de
    estado, num `z3.Fixedpoint` com `engine="spacer"`. Não são precisos o CFA
    nem a tradução para inteiros do PDR:

    $$\mathsf{I}(\mathsf{X}) \to \mathsf{inv}(\mathsf{X}) \qquad
    \mathsf{inv}(\mathsf{X}) \land \mathsf{T}(\mathsf{X},\mathsf{X}') \to \mathsf{inv}(\mathsf{X}') \qquad
    \text{query: } \mathsf{inv}(\mathsf{X}) \land \mathsf{E}(\mathsf{X})$$

    `sat` (o erro é derivável) dá `unsafe`. `unsat` dá `safe`, e o invariante
    são os lemas de $\mathsf{inv}$ no nível $\infty$ (`get_cover_delta(-1, inv)`),
    com cada `Var(i)` trocada pela $i$-ésima variável de `S.X` e, se vierem
    quantificadores, eliminados com `qe`. Das estatísticas guardam-se
    `SPACER max depth` (níveis, o análogo dos frames do PDR),
    `SPACER num queries` (obrigações de prova) e `SPACER num lemmas`. Como no
    PDR, estes números podem variar entre execuções. O tempo é só o da query.

    **`dimensao_inv(inv)`.** O PDR conta lemas, o `itp_mc` conta cláusulas e o
    Spacer não dá nenhuma medida. Para aplicar a mesma métrica aos três,
    `dimensao_inv` passa o invariante por `simplifica`, que o reescreve como
    uma conjunção irredundante de cláusulas $\neg\mathit{cubo}$ (implicados
    primos), e conta as cláusulas e os literais. Assim, as contagens referem-se
    sempre a fórmulas desta forma, e não à maneira como cada algoritmo escreve
    o invariante.
    """)


@app.function
def dimensao_inv(inv):
    """Dimensão de um invariante, com a mesma métrica para os três algoritmos.

    O invariante passa por `simplifica` (conjunção irredundante de cláusulas
    ¬cubo) e contam-se as cláusulas e os literais. Devolve um dicionário com
    `invariante` (a fórmula simplificada), `clausulas` e `literais`, ou None
    se `inv` for None (resultado `unsafe` ou `unknown`).
    """
    if inv is None:
        return None
    f = simplifica(inv)
    cl = [] if z3.is_true(f) else f.children() if z3.is_and(f) else [f]
    return {
        "invariante": f,
        "clausulas": len(cl),
        # cada cubo tem no máximo um literal por variável
        "literais": sum(len(variaveis(c)) for c in cl),
    }


@app.function
def spacer_mc(S, timeout=60_000):
    """Segurança do SFOTS S com o Spacer, por CHCs sobre um predicado inv(X).

    Regras I(X) → inv(X) e inv(X) ∧ T(X, X') → inv(X'), e query inv(X) ∧ E(X),
    num z3.Fixedpoint com engine="spacer" (timeout em ms). Devolve um
    dicionário com `resultado` ("safe", "unsafe" ou "unknown"), `invariante`
    (sobre S.X, sem quantificadores, ou None), `niveis`, `consultas` e `lemas`
    (das estatísticas do Spacer), `estatisticas` (todas as `SPACER ...`) e
    `tempo` (s, só a query).
    """
    fp = z3.Fixedpoint()
    fp.set(engine="spacer", timeout=timeout)
    inv = z3.Function("inv", *[x.sort() for x in S.X], z3.BoolSort())
    fp.register_relation(inv)
    fp.declare_var(*S.X, *S.Xp)
    fp.rule(inv(*S.X), S.I)  # I(X) → inv(X)
    fp.rule(inv(*S.Xp), [inv(*S.X), S.T])  # inv(X) ∧ T(X, X') → inv(X')

    t0 = time.perf_counter()
    r = fp.query(z3.And(inv(*S.X), S.E))  # algum estado de erro é derivável?
    tempo = time.perf_counter() - t0
    resultado = {"unsat": "safe", "sat": "unsafe"}.get(str(r), "unknown")

    def quantificada(f):
        vistos, pilha = set(), [f]
        while pilha:
            e = pilha.pop()
            if e.get_id() not in vistos:
                vistos.add(e.get_id())
                if z3.is_quantifier(e):
                    return True
                pilha.extend(e.children())
        return False

    invariante = None
    if resultado == "safe":
        # lemas de inv no nível ∞, com Var(i) no lugar do i-ésimo argumento
        f = z3.substitute_vars(fp.get_cover_delta(-1, inv), *S.X)
        if quantificada(f):
            g = z3.Goal()
            g.add(f)
            f = z3.Tactic("qe")(g).as_expr()
        invariante = z3.simplify(f)

    st = fp.statistics()
    est = {k: st.get_key_value(k) for k in st.keys() if k.startswith("SPACER")}
    return {
        "resultado": resultado,
        "invariante": invariante,
        "niveis": est.get("SPACER max depth"),
        "consultas": est.get("SPACER num queries"),
        "lemas": est.get("SPACER num lemmas"),
        "estatisticas": est,
        "tempo": tempo,
    }


@app.cell
def _():
    _linhas, _textos = [], []
    for _N in (2, 3):
        for _reg in (False, True):
            _S = anel(_N, _reg)
            _r = spacer_mc(_S)
            _ac = set(acessiveis(_N, _reg))
            _erro_acessivel = any(sum(_s[_N : 2 * _N]) >= 2 for _s in _ac)
            _esperado = "unsafe" if _erro_acessivel else "safe"
            assert _r["resultado"] == _esperado, (_N, _reg, _r["resultado"])
            _d = dimensao_inv(_r["invariante"])
            _cl = _lit = _n_sat = "—"
            if _esperado == "safe":
                _inv, _simp = _r["invariante"], _d["invariante"]
                assert all(e_invariante(_S, _inv).values()), (_N, _inv)
                # simplifica devolve uma fórmula equivalente
                _eq = z3.Solver()
                _eq.add(_inv != _simp)
                assert _eq.check() == z3.unsat, (_N, _inv, _simp)
                _sat = modelos(_inv, _S.X)
                assert _ac <= _sat
                _cl, _lit, _n_sat = _d["clausulas"], _d["literais"], len(_sat)
                _cls = _simp.children() if z3.is_and(_simp) else [_simp]
                _textos.append(
                    f"N = {_N} ({_cl} cláusulas):\n"
                    + "\n".join(f"  {_c}" for _c in _cls)
                )
            _linhas.append(
                f"| {_N} | {'sim' if _reg else 'não'} | {_r['resultado']} | "
                f"{_esperado} ✓ | {_r['niveis']} | {_r['consultas']} | "
                f"{_r['lemas']} | {_cl} | {_lit} | {len(_ac)} | {_n_sat} | "
                f"{_r['tempo']:.3f} s |"
            )
    mo.vstack(
        [
            mo.md(
                "#### Validação de `spacer_mc` para $N = 2, 3$\n\n"
                "| $N$ | regenera | resultado | BFS | níveis | queries | lemas | "
                "cláusulas | literais | acessíveis | estados ⊨ inv | tempo |\n"
                "|---|---|---|---|---|---|---|---|---|---|---|---|\n"
                + "\n".join(_linhas)
            ),
            mo.md(
                "Invariantes do Spacer (versão segura), simplificados com "
                "`dimensao_inv`:\n\n"
                "```text\n" + "\n\n".join(_textos) + "\n```"
            ),
        ]
    )


@app.cell
def _():
    mo.md(r"""
    ### Comparação dos três algoritmos

    `benchmark(N, regenera)` corre `pdr_mc`, `itp_mc` e `spacer_mc` sobre o
    mesmo `anel(N, regenera)` e mede cada chamada com `time.perf_counter()`.
    O tempo é o da função inteira, medido da mesma forma para os três: inclui
    construir o problema (o CFA, no PDR) e extrair o invariante. Fica de fora
    o `dimensao_inv`, que é chamado depois. As iterações são as de cada
    algoritmo:

    | algoritmo | iterações |
    |---|---|
    | PDR | frames ($N$ do PDR) |
    | interpolantes | par $(n,m)$ final e número de pares testados |
    | Spacer | níveis (`SPACER max depth`) e obrigações de prova (`SPACER num queries`) |

    A dimensão do invariante é a de `dimensao_inv`, igual para os três.
    `tabela_benchmark` junta os resultados numa tabela com uma linha por
    algoritmo e num resumo dos tempos.

    A célula seguinte corre o benchmark para $N = 2, 3, 4$, nas duas
    variantes, e confirma com `assert` que:

    - os três algoritmos dão o mesmo resultado, e nenhum dá `unknown`;
    - para $N \le 3$, esse resultado coincide com a pesquisa em largura
      `acessiveis(N, regenera)` (coluna BFS);
    - no caso seguro, todos os invariantes devolvidos, e as suas versões
      simplificadas, passam em `e_invariante`.

    Demora cerca de um minuto, quase todo no PDR com $N = 4$.
    """)


@app.function
def benchmark(N, regenera=False):
    """Corre pdr_mc, itp_mc e spacer_mc sobre anel(N, regenera) (R5).

    Cada chamada é medida com time.perf_counter(). Devolve uma lista com um
    dicionário por algoritmo: `N`, `regenera`, `algoritmo`, `resultado`,
    `tempo` (s), `iteracoes` (texto), `invariante` (o devolvido pelo
    algoritmo, ou None), `dimensao` (o de dimensao_inv, ou None) e
    `detalhes` (o dicionário devolvido pelo algoritmo).
    """
    S = anel(N, regenera)
    algoritmos = [
        ("PDR", pdr_mc, lambda r: f"{r['frames']} frames"),
        ("interpolantes", itp_mc, lambda r: f"(n, m) = {r['par']}, {r['pares']} pares"),
        ("Spacer", spacer_mc, lambda r: f"{r['niveis']} níveis, {r['consultas']} queries"),
    ]
    linhas = []
    for nome, alg, iteracoes in algoritmos:
        t0 = time.perf_counter()
        r = alg(S)
        tempo = time.perf_counter() - t0
        linhas.append(
            {
                "N": N,
                "regenera": regenera,
                "algoritmo": nome,
                "resultado": r["resultado"],
                "tempo": tempo,
                "iteracoes": iteracoes(r),
                "invariante": r["invariante"],
                "dimensao": dimensao_inv(r["invariante"]),
                "detalhes": r,
            }
        )
    return linhas


@app.function
def tabela_benchmark(linhas):
    """Tabela markdown dos resultados de `benchmark` (uma linha por algoritmo,
    com a coluna BFS dada pela chave `bfs`, se existir) e resumo dos tempos."""

    def seg(t):
        return f"{t:.3f} s" if t < 1 else f"{t:.1f} s"

    def sim(reg):
        return "sim" if reg else "não"

    completa = [
        "| $N$ | regenera | algoritmo | resultado | BFS | tempo | iterações | "
        "cláusulas | literais |",
        "|---|---|---|---|---|---|---|---|---|",
    ]
    for l in linhas:
        d = l["dimensao"]
        completa.append(
            f"| {l['N']} | {sim(l['regenera'])} | {l['algoritmo']} | "
            f"{l['resultado']} | {l.get('bfs', '—')} | {seg(l['tempo'])} | "
            f"{l['iteracoes']} | {d['clausulas'] if d else '—'} | "
            f"{d['literais'] if d else '—'} |"
        )

    algs = list(dict.fromkeys(l["algoritmo"] for l in linhas))
    tempos = {}
    for l in linhas:
        tempos.setdefault((l["N"], l["regenera"]), {})[l["algoritmo"]] = l["tempo"]
    resumo = [
        "| $N$ | regenera | " + " | ".join(algs) + " |",
        "|---|---|" + "---|" * len(algs),
    ] + [
        f"| {N} | {sim(reg)} | " + " | ".join(seg(ts[a]) for a in algs) + " |"
        for (N, reg), ts in sorted(tempos.items())
    ]
    return mo.vstack(
        [
            mo.md("\n".join(completa)),
            mo.md("Resumo dos tempos:\n\n" + "\n".join(resumo)),
        ]
    )


@app.cell
def _():
    res_bench = []
    with mo.status.spinner(title="Benchmark para N = 2, 3, 4") as _sp:
        for _N in (2, 3, 4):
            for _reg in (False, True):
                _sp.update(subtitle=f"N = {_N}, regenera = {_reg}")
                _S = anel(_N, _reg)
                _ls = benchmark(_N, _reg)
                _res = {_l["resultado"] for _l in _ls}
                # os três concordam entre si e nenhum fica sem resposta
                assert len(_res) == 1 and "unknown" not in _res, (_N, _reg, _ls)
                if _N <= 3:
                    # e coincidem com a pesquisa em largura
                    _ac = acessiveis(_N, _reg)
                    _erro = any(sum(_s[_N : 2 * _N]) >= 2 for _s in _ac)
                    assert _res == {"unsafe" if _erro else "safe"}, (_N, _reg, _res)
                for _l in _ls:
                    _l["bfs"] = "✓" if _N <= 3 else "—"
                    if _l["resultado"] == "safe":
                        for _inv in (_l["invariante"], _l["dimensao"]["invariante"]):
                            assert all(e_invariante(_S, _inv).values()), (
                                _N,
                                _l["algoritmo"],
                                _inv,
                            )
                res_bench.extend(_ls)
    tabela_benchmark(res_bench)
    return (res_bench,)


@app.cell
def _():
    botao_n5 = mo.ui.run_button(
        label="Acrescentar N = 5 à comparação",
        tooltip="O PDR demora vários minutos",
    )
    botao_n5
    return (botao_n5,)


@app.cell
def _(botao_n5, res_bench):
    mo.stop(
        not botao_n5.value,
        mo.md(
            "*Carrega no botão para correr o benchmark com $N = 5$ nas duas "
            "variantes. O PDR demora vários minutos.*"
        ),
    )
    _linhas = []
    with mo.status.spinner(title="Benchmark para N = 5") as _sp:
        for _reg in (False, True):
            _sp.update(subtitle=f"regenera = {_reg}")
            _S = anel(5, _reg)
            _ls = benchmark(5, _reg)
            _res = {_l["resultado"] for _l in _ls}
            assert len(_res) == 1 and "unknown" not in _res, (_reg, _ls)
            for _l in _ls:
                if _l["resultado"] == "safe":
                    for _inv in (_l["invariante"], _l["dimensao"]["invariante"]):
                        assert all(e_invariante(_S, _inv).values()), (_l["algoritmo"], _inv)
            _linhas.extend(_ls)
    tabela_benchmark(res_bench + _linhas)


@app.cell
def _():
    mo.md(r"""
    ### Escalabilidade e limite prático

    Tempos numa execução de referência (versão segura / com regeneração),
    com $N = 5$ obtido pelo botão. Os valores mudam de máquina para máquina e
    entre execuções (também as dimensões do PDR), mas as ordens de grandeza
    mantêm-se:

    | $N$ | PDR | interpolantes | Spacer | cláusulas / literais (PDR, itp, Spacer) |
    |---|---|---|---|---|
    | 2 | 1.0 s / 1.9 s | 0.08 s / 0.10 s | 0.01 s / 0.02 s | 4/8, 6/12, 4/8 |
    | 3 | 6.7 s / 6.9 s | 0.27 s / 0.17 s | 0.05 s / 0.06 s | 14/30, 11/23, 12/24 |
    | 4 | 33 s / 19 s | 1.1 s / 0.30 s | 0.15 s / 0.11 s | 27/57, 17/36, 24/48 |
    | 5 | 165 s / 42 s | 5.6 s / 0.62 s | 0.24 s / 0.19 s | 42/86, 24/51, 40/80 |

    Os três dão sempre a mesma resposta: `safe` na versão original e
    `unsafe` com regeneração, para todos os $N$.

    **Spacer.** É o mais rápido, por uma a três ordens de grandeza, e o que
    cresce mais devagar (fora da tabela, $N = 6$ resolve-se em menos de meio
    segundo). O invariante tem sempre $2N(N-1)$ cláusulas binárias: nunca
    estão dois de $c_0,\dots,c_{N-1},t_0,\dots,t_{N-1}$ verdadeiros ao mesmo
    tempo, exceto $c_i$ com $t_i$. É o invariante mais fraco dos três (com
    $N = 3$, 80 estados contra 36 acessíveis): não diz que há pelo menos um
    testemunho, porque isso não é preciso para a segurança. Com regeneração,
    para em 6 níveis para todo o $N$: a regra inicial mais as 5 transições do
    traço mais curto.

    **Interpolantes.** No caso seguro, termina sempre no par $(0,1)$, ao fim
    de 2 pares, e o número de iterações não cresce com $N$. O tempo cresce
    (cerca de ×4 a ×5 por cada processo a mais), porque cada `interpolate` é um
    problema de CHCs com $3N$ variáveis por cópia, seguido de `qe`. Para
    $N = 2, \dots, 5$, o invariante é equivalente a $f1 \land f2 \land f3$
    (verificado à parte com o Z3), que descreve exatamente os estados
    acessíveis: um testemunho, o processo que o tem inativo, à espera ou na
    secção crítica, e os outros inativos ou à espera, num total de
    $N \cdot 3 \cdot 2^{N-1}$ estados (36 para $N = 3$, 96 para $N = 4$). A
    partir de $N = 3$ é também o que tem menos cláusulas. Com
    regeneração, deteta o erro em $(2,3)$, ao fim de 6 pares: como $R_n$ e
    $U_m$ usam $\mathsf{T}_\varepsilon$, $Q_{n,m}$ é satisfazível logo que
    $n + m$ chega a 5, o comprimento do traço mais curto do BMC.

    **PDR.** O número de frames cresce devagar (de 6 para 10 no caso seguro;
    7 com regeneração, isto é, `system → do`, as 5 transições do traço e
    `do → error`), mas o tempo dispara: cerca de ×5 a ×7 de um $N$ para o
    seguinte, até quase 3 minutos com $N = 5$ no caso seguro. O PDR acumula
    também muito mais lemas do que o invariante precisa: o `dimensao` de
    `pdr_mc` dá 4 a 8 vezes mais lemas do que as cláusulas que sobram depois
    do `simplifica` (com $N = 5$, 338 lemas para 42 cláusulas).

    **Porque é o `pdr_lia.py` que fixa o limite.** O código do `PDR` explica
    este crescimento:

    - **Não é incremental.** Cada `tem_predecessor` cria um `z3.Solver()`
      novo e volta a afirmar o frame $F_{i-1}$ (todos os lemas de nível
      $\ge i-1$), a relação $\tau$ inteira ($4N$ ou $5N$ passos, cada um com
      uma igualdade por cada uma das $3N$ variáveis) e o cubo. Há uma consulta destas por
      cada obrigação de prova, por cada literal que a generalização tenta
      tirar, por cada nível para onde se tenta empurrar um lema novo e, na
      propagação, por cada lema em cada nível. O número de consultas cresce
      com os lemas e com os níveis, e cada consulta cresce com $N$ e com os
      lemas.
    - **Generalização fraca e sem subsunção.** `generaliza` tira literais
      relativamente a $F_{i-1}$, sem juntar $\neg\mathit{cubo}$ como na
      indução relativa do IC3, e `novo_lema` só deita fora cubos repetidos.
      Os lemas acumulam-se (338 com $N = 5$, para um invariante de 42
      cláusulas) e todos entram em todas as consultas seguintes.
    - **Inteiros em vez de booleanos.** A tradução do CFA obriga a trabalhar
      em LIA, com $3N$ inteiros restritos a $\{0,1\}$. Os cubos do MBP vêm em
      igualdades e desigualdades lineares, e `literais` parte cada igualdade
      em $\le$ e $\ge$, o que duplica os literais que a generalização tem de
      testar.

    O Spacer trabalha diretamente sobre os booleanos, com *solvers*
    incrementais e generalização indutiva, e por isso evita estes custos.

    **Onde fica o limite.** A tabela automática fica em $N = 4$: aí o PDR já
    leva quase um minuto para as duas variantes (33 s + 19 s), e a célula
    toda cerca de um minuto. Com $N = 5$ o PDR passa dos três minutos
    (165 s + 42 s), como o enunciado previa, e por isso fica atrás do botão.
    Ao ritmo de ×5 por processo, $N = 6$ levaria da ordem de um quarto de
    hora só no caso seguro (extrapolação, não medido). O limite é só do PDR:
    o algoritmo de interpolantes e, sobretudo, o Spacer aguentariam valores
    de $N$ bem maiores.
    """)


if __name__ == "__main__":
    app.run()
