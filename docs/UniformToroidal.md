# §1 · Probabilidad uniforme en el toro discreto

## Ecuación en limpio

Para un módulo entero $q\ge 1$, un radio entero $\tau\ge 0$ y cualquier centro fijo $b\in\mathbb Z_q$, sea $r_q(a,b)$ el representante de $(a-b)\bmod q$ en $\{0,\dots,q-1\}$ y sea $d_q(a,b)=\min\{r_q(a,b),q-r_q(a,b)\}$.

$$
\boxed{\#\{a\in\mathbb Z_q:d_q(a,b)\le \tau\}=\min(q,2\tau+1)}
$$

Si $A$ se elige uniformemente de los $q$ residuos:

$$
\boxed{P_{\mathrm{uniforme}}(q,\tau)=\Pr[d_q(A,b)\le\tau]=\frac{\min(q,2\tau+1)}{q}}
$$

### Cómo se verificó

La traslación modular $a\mapsto a-b$ es una biyección, por lo que basta contar alrededor de cero. Si $2\tau+1<q$, los residuos buscados son la unión disjunta de los intervalos enteros $[0,\tau+1)$ y $[q-\tau,q)$, con tamaños $\tau+1$ y $\tau$. Si $2\tau+1\ge q$, todo residuo está a distancia como máximo $\lfloor q/2\rfloor\le\tau$.

`card_min_le` comprueba el conteo en cero. `fin_sub_val_as_int_mod` conecta la resta de `Fin q` con el módulo entero; `card_toroidal_ball` cubre cualquier centro. `p_uniforme` prueba la probabilidad en `ℚ` usando el conteo dividido por $q$, no una división en naturales.

| Módulo | Radio | Conteo | Probabilidad |
| --- | ---: | ---: | ---: |
| 16 | 4 | 9 | 9/16 |
| 17 | 4 | 9 | 9/17 |
| 3329 | 832 | 1665 | 1665/3329 |

Los tres valores se verifican como corolarios nombrados: `acc_q16`, `acc_q17`, `acc_q3329`. Las pruebas también cubren $q=1$, radio cero, el umbral de saturación, un centro distinto de cero y el cruce modular.

**Alcance:** se verifica el baseline uniforme para radios enteros, no la exactitud empírica de un modelo ni la fórmula de la distribución uniforme en el toro continuo.

### Pasaje para §1

> Verificado en Lean 4.36.0 con Mathlib v4.36.0. Para todos los módulos enteros $q\ge1$, todos los radios enteros $\tau\ge0$ y cualquier centro fijo, el número de residuos a distancia circular a lo sumo $\tau$ es $\min(q,2\tau+1)$. La probabilidad exacta bajo el azar uniforme es esa cantidad dividida por $q$. Los casos $q=16,17,3329$ son corolarios del resultado general.

[Formalización](../MathAudit/UniformToroidal.lean) · [Pruebas y auditoría de axiomas](../tests/UniformToroidal.lean)
