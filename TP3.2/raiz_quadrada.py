import marimo

__generated_with = "0.25.1"
app = marimo.App(width="medium")


@app.cell
def _():
    import time
    import marimo as mo
    from z3 import (
        And, Not, BoolVal, BoolSort, IntSort, Int, Ints, Function,
        BitVec, BitVecVal, BitVecSort, ULE, ULT, ZeroExt,
        BVAddNoOverflow, Fixedpoint, Solver, Z3Exception,
    )

    return (
        And,
        BVAddNoOverflow,
        BitVec,
        BitVecSort,
        BitVecVal,
        BoolSort,
        BoolVal,
        Fixedpoint,
        Function,
        Int,
        IntSort,
        Ints,
        Not,
        Solver,
        ULE,
        ULT,
        Z3Exception,
        ZeroExt,
        mo,
        time,
    )


@app.cell
def _(mo):
    mo.md(r"""
    # Link do chat com LLM

    https://share.gemini.google/yDefDMyTJ1Rk
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    # Exercício 2 — Raiz quadrada inteira

    ```
    INPUT  n
    assume 0 <= n < B
    r, s, t = 0, 1, 1
    while s <= n:
        r, t = r + 1, t + 2
        s = s + t
    OUTPUT r
    assert r^2 <= n < (r+1)^2
    ```

    Variáveis: inteiros sem sinal de $w$ bits ($w$ par). Notação: $M = 2^w$.
    **Erro** = *overflow* na soma `s + t`. Pós-condição:
    $\text{Post}(n,r) \equiv r^2 \le n < (r+1)^2$.

    ---
    ## Ideia central: o invariante do ciclo

    $$I \;\equiv\; t = 2r+1 \;\wedge\; s = (r+1)^2 \;\wedge\; r^2 \le n$$

    Porquê? Cada volta soma o próximo número ímpar a $s$, e a soma dos
    primeiros ímpares é um quadrado perfeito.
    """)
    return


@app.cell
def _(mo):
    w_sim = mo.ui.slider(steps=[2, 4, 6, 8, 10], value=4, label="w (bits)")
    n_sim = mo.ui.number(start=0, stop=1023, value=10, label="n")
    mo.hstack([w_sim, n_sim], justify="start")
    return n_sim, w_sim


@app.cell
def _(mo, n_sim, w_sim):
    def simular(n, w):
        M = 2 ** w
        r, s, t = 0, 1, 1
        linhas = [dict(passo=0, r=r, s=s, t=t,
                       **{"t=2r+1": t == 2*r+1, "s=(r+1)²": s == (r+1)**2})]
        while s <= n:
            r, t = r + 1, t + 2
            if s + t >= M:
                linhas.append(dict(passo=len(linhas), r=r, s="s+t=%d ≥ %d" % (s+t, M),
                                   t=t, **{"t=2r+1": True, "s=(r+1)²": False}))
                return linhas, "ERRO: overflow"
            s = s + t
            linhas.append(dict(passo=len(linhas), r=r, s=s, t=t,
                               **{"t=2r+1": t == 2*r+1, "s=(r+1)²": s == (r+1)**2}))
        ok = r*r <= n < (r+1)*(r+1)
        return linhas, ("termina com r=%d, asserção %s" % (r, "OK" if ok else "FALHA"))

    if n_sim.value >= 2 ** w_sim.value:
        _out = mo.md("⚠️ n não cabe em w bits (n < 2^w).")
    else:
        _linhas, _res = simular(n_sim.value, w_sim.value)
        _out = mo.vstack([mo.ui.table(_linhas, selection=None), mo.md(f"**Resultado:** {_res}")])
    _out
    return


@app.cell
def _(mo):
    mo.md(r"""
    ---
    # 1. O CFA

    CINCO locais: INIT, SKIP, BODY, ERROR e STOP.
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    **Weakest pre-condition de cada local**

    * $wp(\text{Error}) = \bot$

    * $wp(\text{Stop}) = \text{Post}(n,r)$, onde $\text{Post}(n,r) \equiv r^2 \le n < (r+1)^2$

    * $wp(\text{Body}) = (s + t < 2^w) \wedge wp(\text{Skip})[r, t, s := r{+}1,\ t{+}2,\ s{+}t]$
      *(vem de $(s+t \ge 2^w \to wp(\text{Error})) \wedge (s+t < 2^w \to wp(\text{Skip})[r,t,s := r{+}1, t{+}2, s{+}t])$)*

    * $wp(\text{Skip}) = \big(s > n \to \text{Post}(n,r)\big) \wedge \big(s \le n \to wp(\text{Body})\big)$
      *(recursiva, por causa do ciclo $\text{Skip} \to \text{Body} \to \text{Skip}$; o invariante $I$ resolve-a)*

    * $wp(\text{Init}) = (0 \le n < B) \to wp(\text{Skip})[r, s, t := 0, 1, 1]$
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ---
    # 2. Os dois sistemas de CHCs

    Uma CHC lê-se *conclusão ← premissas ∧ condições*.

    **Orientado às pós-condições (forward)** — `Inv` = estados alcançáveis

    1. $Inv(n,0,1,1) \leftarrow 0 \le n < B$
    2. $Inv(n,r{+}1,s{+}t{+}2,t{+}2) \leftarrow Inv(n,r,s,t) \wedge s \le n \wedge s{+}t{+}2 < M$
    3. $\bot \leftarrow Inv(n,r,s,t) \wedge s \le n \wedge s{+}t{+}2 \ge M$  *(overflow)*
    4. $\bot \leftarrow Inv(n,r,s,t) \wedge s > n \wedge \neg\text{Post}(n,r)$  *(asserção)*

    **Orientado às pré-condições (backward)** — `Bad` = estados de onde se chega ao erro

    1. $Bad(n,r,s,t) \leftarrow s \le n \wedge s{+}t{+}2 \ge M$
    2. $Bad(n,r,s,t) \leftarrow s > n \wedge \neg\text{Post}(n,r)$
    3. $Bad(n,r,s,t) \leftarrow s \le n \wedge s{+}t{+}2 < M \wedge Bad(n,r{+}1,s{+}t{+}2,t{+}2)$
    4. $\bot \leftarrow 0 \le n < B \wedge Bad(n,0,1,1)$

    Resposta do Spacer: **`unsat`** = ⊥ inalcançável = **seguro**;
    **`sat`** = há contra-exemplo = **inseguro**.
    """)
    return


@app.cell
def _(
    And,
    BVAddNoOverflow,
    BitVec,
    BitVecSort,
    BitVecVal,
    BoolSort,
    BoolVal,
    Fixedpoint,
    Function,
    Int,
    IntSort,
    Not,
    ULE,
    ULT,
    Z3Exception,
    ZeroExt,
    time,
):
    def resolver(w, B, tipo="bv", sentido="pos", timeout=8000):
        """Devolve (resultado do Spacer, tempo em s). tipo: 'bv' | 'int'; sentido: 'pos' | 'pre'."""
        M = 2 ** w
        if tipo == "bv":
            S = BitVecSort(w)
            V = lambda x: BitVec(x, w)
            val = lambda k: BitVecVal(k, w)
            le, lt = ULE, ULT
            ok = lambda a, b: BVAddNoOverflow(a, b, False)  # True = sem overflow

            def Post(n, r):
                R, N = ZeroExt(w, r), ZeroExt(w, n)
                return And(ULE(R * R, N), ULT(N, (R + 1) * (R + 1)))

            pos = lambda n: BoolVal(True)
        else:
            S = IntSort()
            V = lambda x: Int(x)
            val = lambda k: k
            le, lt = (lambda a, b: a <= b), (lambda a, b: a < b)
            ok = lambda a, b: a + b < M
            Post = lambda n, r: And(r * r <= n, n < (r + 1) * (r + 1))
            pos = lambda n: n >= 0

        n, r, s, t = V("n"), V("r"), V("s"), V("t")
        Init = And(pos(n), lt(n, val(B)))

        fp = Fixedpoint()
        fp.set(engine="spacer")
        fp.set(timeout=timeout)
        P = Function("P", S, S, S, S, BoolSort())
        Err = Function("Err", BoolSort())
        fp.register_relation(P, Err)
        fp.declare_var(n, r, s, t)

        if sentido == "pos":  # forward: P = Inv
            fp.rule(P(n, val(0), val(1), val(1)), Init)
            fp.rule(P(n, r + 1, s + t + 2, t + 2), [P(n, r, s, t), le(s, n), ok(s, t + 2)])
            fp.rule(Err(), [P(n, r, s, t), le(s, n), Not(ok(s, t + 2))])
            fp.rule(Err(), [P(n, r, s, t), lt(n, s), Not(Post(n, r))])
        else:  # backward: P = Bad
            fp.rule(P(n, r, s, t), [le(s, n), Not(ok(s, t + 2))])
            fp.rule(P(n, r, s, t), [lt(n, s), Not(Post(n, r))])
            fp.rule(P(n, r, s, t), [le(s, n), ok(s, t + 2), P(n, r + 1, s + t + 2, t + 2)])
            fp.rule(Err(), [Init, P(n, val(0), val(1), val(1))])

        t0 = time.time()
        try:
            res = str(fp.query(Err()))
        except Z3Exception:
            res = "timeout"
        return res, round(time.time() - t0, 2)

    return (resolver,)


@app.cell
def _(mo):
    mo.md(r"""
    ### Experiência com o Spacer

    Escolhe os valores de $w$ e o *timeout* e carrega no botão
    (com $w=8$ pode demorar alguns minutos).
    """)
    return


@app.cell
def _(mo):
    ws = mo.ui.multiselect(options=["4", "6", "8"], value=["4", "6"], label="w")
    tmo = mo.ui.slider(start=2, stop=30, value=8, label="timeout (s)")
    botao = mo.ui.run_button(label="Correr Spacer")
    mo.hstack([ws, tmo, botao], justify="start")
    return botao, tmo, ws


@app.cell
def _(botao, mo, resolver, tmo, ws):
    mo.stop(not botao.value, mo.md("*Carrega em «Correr Spacer».*"))
    _linhas = []
    for _w in sorted(int(x) for x in ws.value):
        _B = (2 ** (_w // 2) - 1) ** 2
        for _tipo in ("bv", "int"):
            for _sent in ("pos", "pre"):
                _a, _ta = resolver(_w, _B, _tipo, _sent, tmo.value * 1000)
                _b, _tb = resolver(_w, _B + 1, _tipo, _sent, tmo.value * 1000)
                _linhas.append({
                    "w": _w, "B": _B,
                    "modelo": "BitVec" if _tipo == "bv" else "Int",
                    "sistema": "forward (pós)" if _sent == "pos" else "backward (pré)",
                    "B → (esperado unsat)": f"{_a} ({_ta}s)",
                    "B+1 → (esperado sat)": f"{_b} ({_tb}s)",
                })
    mo.ui.table(_linhas, selection=None)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ### Limites encontrados (medidos, timeout de 8 s)

    | w | B | BitVec forward | BitVec backward | Int forward | Int backward |
    |---|---|---|---|---|---|
    | 4 | 9   | ✔ 0.4 s | ✔ 0.05 s | ✔ 0.2 s | ✔ 0.06 s |
    | 6 | 49  | ✘ timeout | ✔ 0.6 s | ✔ 1.3 s | ✔ 0.3 s |
    | 8 | 225 | ✘ timeout | ✘ timeout | ✘ timeout | ✔ 3.4 s |

    ✔ = respondeu `unsat` com B e `sat` com B+1 (correto). ✘ = não respondeu a tempo.
    (Tempos dependem da máquina; volta a correr acima para confirmar.)

    **Interpretação**

    - **BitVec:** o Z3 traduz para bits (*bit-blasting*), e a multiplicação
      `r*r` da asserção é cara. O custo cresce depressa com $w$.
    - **Int:** o invariante $s=(r+1)^2$ é **não linear** e o Spacer só procura
      invariantes lineares. Sem o invariante, desenrola o ciclo (~$2^{w/2}$ passos)
      e acaba por não responder.
    - O sistema **backward** escalou melhor do que o forward neste problema.
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ---
    # 3. O maior $B$ com `error` inacessível

    O erro acontece quando $s \le n$ e $s' = s+t+2 \ge 2^w$. Pelo invariante,
    $s' = (r+2)^2$. Como $w$ é par, $2^w = (2^{w/2})^2$, e o primeiro $r$ com
    $(r+2)^2 \ge 2^w$ é $r+2 = 2^{w/2}$, onde $s = (2^{w/2}-1)^2$. Logo:

    $$\boxed{B_{\max} = \left(2^{w/2}-1\right)^2 = 2^w - 2^{w/2+1} + 1}$$

    **Seguro para $B_{\max}$.** Se $n < B_{\max}$ e o ciclo corre, então
    $(r+1)^2 = s \le n < (2^{w/2}-1)^2$, logo $r+2 \le 2^{w/2}-1$ e
    $s' = (r+2)^2 \le (2^{w/2}-1)^2 < 2^w$. Sem overflow.

    **Inseguro para $B_{\max}+1$.** Com $n = B_{\max}$ (agora permitido), o ciclo
    chega a $r = 2^{w/2}-2$, com $s = B_{\max} \le n$, entra e calcula
    $s' = 2^w$: overflow.

    Verificações automáticas abaixo.
    """)
    return


@app.cell
def _(mo):
    mo.md("""
    ### (a) Força bruta: o menor `n` que dá erro
    """)
    return


@app.cell
def _(mo):
    def tem_erro(n, w):
        M = 2 ** w
        r, s, t = 0, 1, 1
        while s <= n:
            r, t = r + 1, t + 2
            if s + t >= M:
                return True
            s += t
        assert r * r <= n < (r + 1) ** 2  # asserção nunca falha
        return False

    _linhas = []
    for _w in (2, 4, 6, 8, 10, 12):
        _menor = next((n for n in range(2 ** _w) if tem_erro(n, _w)), None)
        _formula = (2 ** (_w // 2) - 1) ** 2
        _linhas.append({"w": _w, "menor n com erro": _menor,
                        "(2^(w/2) − 1)²": _formula, "coincide": _menor == _formula})
    mo.vstack([
        mo.ui.table(_linhas, selection=None),
        mo.md("Se o menor `n` com erro é $(2^{w/2}-1)^2$, então com $n < B$ só é "
              "seguro até $B = (2^{w/2}-1)^2$, e com $B+1$ o valor $n=B$ já falha."),
    ])
    return


@app.cell
def _(mo):
    mo.md(r"""
    ### (b) Prova do invariante com o Z3 (em $\mathbb{Z}$, funciona para $w$ grande)

    Basta provar três condições, cada uma como *unsat* da sua negação:

    - **init:** $0 \le n < B \Rightarrow I(n,0,1,1)$
    - **passo:** $I \wedge s \le n \Rightarrow I' \wedge s+t+2 < M$ (inclui *sem overflow*)
    - **saída:** $I \wedge s > n \Rightarrow \text{Post}$

    com $I \equiv t=2r+1 \wedge s=(r+1)^2 \wedge r^2 \le n \wedge n<B$.
    """)
    return


@app.cell
def _(And, Ints, Solver, mo):
    def provar_invariante(w, B):
        M = 2 ** w
        n, r, s, t = Ints("n r s t")
        I = lambda n, r, s, t: And(t == 2*r + 1, s == (r + 1)**2, r*r <= n, n < B)
        obrigacoes = {
            "init":  (And(0 <= n, n < B), I(n, 0, 1, 1)),
            "passo": (And(I(n, r, s, t), s <= n),
                      And(I(n, r + 1, s + t + 2, t + 2), s + t + 2 < M)),
            "saída": (And(I(n, r, s, t), s > n),
                      And(r*r <= n, n < (r + 1)**2)),
        }
        out = {}
        for nome, (hip, conc) in obrigacoes.items():
            sv = Solver()
            sv.add(hip, ~conc)
            out[nome] = str(sv.check())
        return out

    _linhas = []
    for _w in (4, 8, 16, 32, 64):
        _B = (2 ** (_w // 2) - 1) ** 2
        _linhas.append({"w": _w, "B": _B, "caso": "B (seguro)", **provar_invariante(_w, _B)})
    for _w in (4, 8, 16):
        _B = (2 ** (_w // 2) - 1) ** 2 + 1
        _linhas.append({"w": _w, "B": _B, "caso": "B+1 (inseguro)", **provar_invariante(_w, _B)})
    mo.vstack([
        mo.ui.table(_linhas, selection=None),
        mo.md("`unsat` = obrigação provada. Com $B_{\\max}$ as três são `unsat` "
              "(**seguro**); com $B_{\\max}+1$ o **passo** falha (`sat`): "
              "o contra-exemplo é o overflow."),
    ])
    return


@app.cell
def _(mo):
    mo.md(r"""
    ---
    # 4. Terminação

    **Função de ranking:** $\rho(n,s) = n - s$.

    - Enquanto o ciclo corre ($s \le n$), $\rho \ge 0$ (limitada inferiormente).
    - Cada passo faz $s' = s+t+2$ e, pelo invariante, $t = 2r+1 \ge 1$, logo
      $s' \ge s+3$, ou seja $\rho' < \rho$ (decresce estritamente).
    - Uma quantidade natural não decresce indefinidamente, logo o ciclo termina.

    **Em CHCs** (forward em $\mathbb{Z}$): acrescenta-se uma regra que dá ⊥ se o
    ranking **não** decrescer num passo válido, ou se não for limitado:

    - $\bot \leftarrow Inv \wedge s \le n \wedge s{+}t{+}2<M \wedge s{+}t{+}2 \le n \wedge \neg\big(n-(s{+}t{+}2) < n-s\big)$
    - $\bot \leftarrow Inv \wedge s \le n \wedge s{+}t{+}2<M \wedge n-s < 0$

    Se o Spacer responder `unsat`, o ranking decresce sempre e é limitado.
    A condição é **linear** (só $n,s,t$) e o Spacer encontra sozinho o invariante
    linear $t \ge 1$ de que precisa.
    """)
    return


@app.cell
def _(And, BoolSort, Fixedpoint, Function, Int, IntSort, Not, Z3Exception, mo):
    def verificar_ranking(w, timeout=10000):
        M = 2 ** w
        B = (2 ** (w // 2) - 1) ** 2
        n, r, s, t = Int("n"), Int("r"), Int("s"), Int("t")
        fp = Fixedpoint()
        fp.set(engine="spacer")
        fp.set(timeout=timeout)
        P = Function("P", IntSort(), IntSort(), IntSort(), IntSort(), BoolSort())
        E = Function("E", BoolSort())
        fp.register_relation(P, E)
        fp.declare_var(n, r, s, t)
        fp.rule(P(n, 0, 1, 1), And(n >= 0, n < B))
        fp.rule(P(n, r + 1, s + t + 2, t + 2), [P(n, r, s, t), s <= n, s + t + 2 < M])
        fp.rule(E(), [P(n, r, s, t), s <= n, s + t + 2 < M, s + t + 2 <= n,
                      Not(n - (s + t + 2) < n - s)])
        fp.rule(E(), [P(n, r, s, t), s <= n, s + t + 2 < M, n - s < 0])
        try:
            return str(fp.query(E()))
        except Z3Exception:
            return "timeout"

    _linhas = [{"w": _w, "B": (2 ** (_w // 2) - 1) ** 2, "Spacer (esperado unsat)": verificar_ranking(_w)}
               for _w in (4, 6, 8)]
    mo.vstack([
        mo.ui.table(_linhas, selection=None),
        mo.md("`unsat` = o ranking $n-s$ decresce sempre e é limitado ⇒ **o programa termina**."),
    ])
    return


if __name__ == "__main__":
    app.run()
