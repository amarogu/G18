# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.26.0"
app = marimo.App(width="medium")

with app.setup:
    import itertools

    import marimo as mo
    import z3


@app.cell
def _():
    mo.md(r"""
    # TP3 — Exercício 1: Exclusão mútua num anel com testemunho

    ## Alínea 1 — o SFOTS proposicional (R1)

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

    def _conj(f):
        return " ∧ ".join(str(p) for p in f.children())

    _linhas = [
        f"S     = {S3}",
        f"X     = {S3.X}",
        f"X'    = {S3.Xp}",
        f"I(X)  = {_conj(S3.I)}",
        f"E(X)  = {' ∨ '.join(str(p) for p in S3.E.children())}",
        "",
        "Passos τ que compõem T(X, X') (guarda ∧ efeitos; omitem-se as",
        "igualdades x' == x da condição de moldura):",
    ]
    for _r, _i, _tau in S3.transicoes(S3.X, S3.Xp):
        _sem_moldura = [p for p in z3.simplify(_tau).children() if not z3.is_eq(p)]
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
    _s.add([S3.trans(_Xs[j], _Xs[j + 1]) for j in range(_k)])
    # força o processo 0 a entrar na secção crítica no último estado
    _s.add(S3.c(_Xs[_k], 0))
    assert _s.check() == z3.sat
    _m = _s.model()
    _tr = [S3.valor(_m, X) for X in _Xs]
    _linhas = [f"X_0: {S3.mostra(_tr[0])}"]
    for _j in range(_k):
        _passos = [
            f"{r} {i}"
            for r, i, tau in S3.transicoes(_Xs[_j], _Xs[_j + 1])
            if z3.is_true(_m.eval(tau, model_completion=True))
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
                (p[:_n], p[_n:]) for p in modelos(_S.T, _S.X + _S.Xp)
            }
            _pares_py = {
                (s, s2)
                for s in itertools.product((False, True), repeat=_n)
                for _r, _i, s2 in sucessores(_N, s, _reg)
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


if __name__ == "__main__":
    app.run()
