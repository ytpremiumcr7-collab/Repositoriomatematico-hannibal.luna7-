# §15: dos contrastes; §8: equilibrio por componente

## §15 · A contra azar, B emparejado

**A.** Sea $p_0=p_{\rm base}(q,\tau)$ de §1. El nulo del contraste unilateral es $p=p_0$ (también es la frontera del nulo compuesto $p\le p_0$). La cola binomial exige ensayos Bernoulli independientes con esa misma probabilidad bajo el nulo, o un modelo que justifique exactamente esa ley. Una probabilidad marginal por coordenada no establece independencia.

**B.** En las mismas coordenadas, sean \(n_{10}\) los aciertos solo del método y \(n_{01}\) los aciertos solo del baseline. El efecto muestral es \((n_{10}-n_{01})/n\). El nulo de superioridad se refiere a la **diferencia poblacional** (no a la observada). Para pares independientes con probabilidades comunes, la prueba unilateral exacta condiciona al número de discordantes \(d=n_{10}+n_{01}\) y usa la cola de \(\operatorname{Binomial}(d,1/2)\) para \(n_{10}\) en la frontera del nulo de igualdad. Con \(d=0\), el valor p es 1. Si hay dependencia entre coordenadas, preespecificar unidad de inferencia y un análisis por bloques o pares que la respete.

Los efectos mínimos de **+2 pp y +5 pp** equivalen a **1 y 3 aciertos netos** cuando \(n=50\), cualquiera que sea \(p_0\). Son criterios de tamaño de efecto; no equivalen a significancia ni se suman al corte contra azar. Puede aprobarse uno de los dos contrastes y no el otro: contra p=1/2, 32 aciertos observados y un baseline idéntico pasan A pero no B; 30 aciertos con 18 victorias pareadas y ninguna derrota pasan B pero no A, bajo las hipótesis indicadas.

```latex
k^*(p,n,\alpha) = \min\left\{k\in\{0,\ldots,n+1\}:
  \sum_{j=k}^{n}\binom{n}{j}p^j(1-p)^{n-j}\le\alpha\right\},
\qquad k^*=n+1\iff p^n>\alpha .
```
```text
A: p_value = Pr(Binomial(n,p_base) >= hits)
B: diff = (n10-n01)/n; under the equality boundary use
   Pr(Binomial(n10+n01,1/2) >= n10), if the paired model justifies it
Effect gates at n=50: n10-n01 >= 1 (+2 pp) or >= 3 (+5 pp)
k_star = n+1 iff p^n > alpha; this means no observable cutoff
```

La convención \(n+1\) hace no vacío el conjunto para \(0\le\alpha\le1\): la cola vacía vale cero. La cola en \(k=n\) es \(p^n\), la menor cola observable; por eso \(p=1\) no es necesario. Por ejemplo, \(p=.99,n=50,\alpha=.05\) da \(k^*=51\).

La monotonía en \(p\) se obtiene acoplando \(n\) uniformes **independientes** y usando los mismos uniformes para ambos parámetros: cada indicador y, por tanto, cada cola aumenta al subir \(p\). Para \(1\le k\le n\) la cola es estrictamente creciente en el interior: existe un evento de probabilidad positiva con \(k-1\) uniformes debajo de \(p_1\), uno entre \(p_1,p_2\) y los restantes encima de \(p_2\). Esto también fija sin ambigüedad los extremos:

```text
p31 = root[Pr(Binomial(50,p) >= 31) = 1/20] ~ 0.493959252109
p32 = root[Pr(Binomial(50,p) >= 32) = 1/20] ~ 0.514230848799
k_star(p,50,1/20) == 32  iff  p31 < p <= p32
9/16 -> 35; 9/17 -> 33; 1665/3329 -> 32
```

En el extremo izquierdo 31 ya basta; en el extremo derecho 32 todavía basta. Los [tres cortes racionales están en Lean](../MathAudit/RationalBinomial.lean); la monotonía en \(p\) se documenta por acoplamiento y los bordes decimales se acotan con [racionales exactos en Python](../examples/section15_cutoffs.py). El contraste B no se declara ejecutado sin los pares originales.

## §8 · Máscara simétrica: propiedad dentro de cada componente

Use pesos simétricos no negativos \(W\) y masas de fila estrictamente positivas \(d_i=\sum_j W_{ij}\). Para atención enmascarada, \(W_{ij}=M_{ij}e^{z_{ij}}\) si \(M,z\) son simétricos; no hace falta que el Gram crudo tenga entradas no negativas. Sea \(P_{ij}=W_{ij}/d_i\). No se sustituye \(P\) por el Gram o \(W\) en la ecuación de estacionariedad.

```text
mu stationary for P  iff  mu_i/d_i is constant on every support component
uniform stationary for P  iff  d_i is constant on every support component
                          iff  P is symmetric
```

La constancia se exige en cada componente por separado. Dos componentes distintas pueden tener masas distintas **o coincidir**; la igualdad numérica no caracteriza conectividad. Las estacionarias no negativas y normalizadas son mezclas de las distribuciones proporcionales a \(d\) en cada componente, con pesos totales arbitrarios entre componentes. Para la prueba, la estacionariedad da \(Wu=Du\) con \(u_i=\mu_i/d_i\). La energía \(\sum_{ij}W_{ij}(u_i-u_j)^2\) es cero; cada término en una arista positiva fuerza la igualdad. La implicación inversa se verifica fila a fila.

[Lean](../MathAudit/MaskedStationaryComponents.lean) prueba la caracterización por aristas, su extensión por caminos y las equivalencias del uniforme. Las [pruebas](../tests/MaskedStationaryComponents.lean) incluyen dos bloques aislados 2×2, uno con pesos 1 y otro con pesos 2: \(d=(2,2,4,4)\) y el uniforme sigue estacionario. También incluyen una ley estacionaria con todo el peso en el primer bloque y un ejemplo conectado de dos vértices donde la estacionaria es (1/3,2/3), no uniforme: son iguales los cocientes, no las probabilidades. No se afirma unicidad global sin conectividad ni convergencia sin las condiciones de la cadena. Una fila vacía de atención estricta sigue dando cero, pero no es una fila de Markov; para modelarla como cadena se excluye o se define una transición adicional explícita.

## Clasificación de la siguiente auditoría

Clasificar **enunciados**, no secciones enteras. **A**: identidad o teorema formal; **B**: aplicación condicionada a una hipótesis del modelo; **C**: evidencia en una prueba numérica o ensayo. Ausencia de verificación no se convierte en evidencia.

| Sección | A: qué se puede invocar hoy | B: qué falta declarar | C: qué se puede reportar |
| --- | --- | --- | --- |
| §2 | Conservación y composición de masas por fibra. | Qué ley se pliega y qué independencia se supone. | Ejemplo finito, no ensayo del modelo. |
| §5 | Momentos con entradas arbitrarias y masa de sus pesos. | Inicialización, índices, ε y variante exacta. | Sin prueba de rendimiento del optimizador en el repo. |
| §7 | Clifford explícito y obstrucción a cuarta gamma. | Firma, forma de entradas y transformación de toda la capa. | No se valida un modelo GNN. |
| §8 | Gram, balance y estacionariedad por componentes. | Máscara simétrica, filas no vacías; derivadas/bordes si hay potenciales físicos. | Contraejemplo de bloques y comparadores sintéticos; no aceleración universal. |
| §9 | Nulidad exacta por fila. | Definir estimadores, unidades y condición de conjugación si es física. | Sin medición en un modelo real. |
| §11 | Máscara, salida, covarianza, raíz y estacionariedad en logits. | Generador de canales, tarea y si se mide raíz o dinámica. | PCA sintético y piloto de bisección, no eficacia en un transformer. |
| §12 | Conmutación y preservación por conjugación. | Operador hermitiano, dominio, orden del conmutador y observable. | Ejemplos algebraicos, no evolución de un modelo completo. |
| §14 | Identidades algebraicas reutilizables donde se declaran. | Variables, unidades, dominio y ley física elegida. | No convertir una analogía en evidencia física. |
