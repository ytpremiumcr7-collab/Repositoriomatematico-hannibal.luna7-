# Auditoría de composición: pruebas finitas, no extrapolaciones

Se distingue entre identidad probada en Lean, enumeración finita, verificación numérica y ensayo de malla grande. El resultado de una capa no se presenta como resultado de otra.

## 1. Atención y aritmética de regresión

- **Lean:** la máscara se reindexa con las claves; los logits y penalizaciones fuera del soporte son irrelevantes. Si cambian los pesos, existe un valor indicador de una coordenada que detecta el cambio; no se garantiza que *los valores del modelo* lo detecten.
- **Python:** 4608 casos deterministas (todos los 16 soportes de cuatro claves, 24 permutaciones de canales, tres filas de logits base y cuatro valores de λ, con desplazamientos por canal del par que son comunes a sus cuatro componentes). Incluye soporte vacío y logits de magnitud 1000 con cálculo centrado.
- **§1:** 95 680 combinaciones de centro y radio entero, para todo módulo de 1 a 64 y radios de −1 a $q+1$, enumerando todos los residuos por caso. Es una regresión del teorema general, no su reemplazo.
- **Grupos:** 424 subconjuntos conectados de tamaños 1–4 en el toro 4×4, enumerados por dos vías. Cada grupo tiene exactamente tantas representaciones ancladas como miembros.

## 2. Ising: separación entre propuesta geométrica y propuesta según el estado

- **Energía de frontera:** 768 comparaciones exactas contra el recálculo completo de energía (los 16 estados, sus 16 subconjuntos a invertir y tres campos). Incluye el conjunto vacío, el flip global y campos de ambos signos.
- **Wolff** es un comparador conocido, no una invención de ▲AI. Aquí es ferromagnético, de acoplamiento unitario, campo externo cero y con malla periódica. Elige un sitio uniforme y activa enlaces entre espines iguales con probabilidad $1-e^{-2/T}$; invierte el grupo de la semilla. Véase el [artículo original de Wolff](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.62.361).
- Para ver el encaje, fije un grupo conexo. Su probabilidad interna de conectarse no cambia al invertir todos sus espines. Sea $a$ el número de enlaces de frontera alineados antes del flip, y $b$ el número después. La frontera contribuye con $e^{-2\beta a}$ hacia delante y $e^{-2\beta b}$ hacia atrás; $\Delta E=2(a-b)$. Lean prueba la identidad de los factores de Boltzmann; **no** formaliza por sí solo toda la construcción del núcleo.
- **Enumeración:** en la plaqueta se suman todas las combinaciones de enlaces y sitios semilla. Se verifican balances, normalización y estacionariedad en cinco temperaturas. Control negativo: con campo externo $h=0.25$, el núcleo de campo cero **no** preserva la nueva Gibbs. No reutilizarlo fuera de sus hipótesis.

```text
boundary_delta_E = 2 * (aligned_before - aligned_after)  # J=1, h=0
forward_flow  = exp(-beta*E)           * exp(-2*beta*aligned_before)
backward_flow = exp(-beta*(E+delta_E)) * exp(-2*beta*aligned_after)
```
 
## 3. Uniformidad geométrica en tamaños grandes

Rechazar un subconjunto uniforme de tamaño $k$ si no es conexo produce una ley uniforme **condicionada a que se acepte**; cero aciertos en 10 000 intentos no demuestra imposibilidad. Se auditó el costo de la versión directa por tamaño y malla. En 10×10 para $k=64$ sí hubo suficientes aciertos como para probar una variante exacta: una mezcla de 95 % de flips simples y 5 % de propuestas uniformes conexas de tamaño exactamente 64. Se truncó el rechazo tras 1024 intentos por propuesta y el agotamiento del presupuesto equivale a quedarse en el estado; esta decisión no depende de los espines y no altera la simetría. Este brazo no equivale a elegir uniformemente un tamaño entre 1 y 64. Quedan sin medir los brazos uniformes completos de tamaños grandes.

## 4. Medición y reproducibilidad

Cinco semillas por comparación, mallas 10×10 y 20×20, temperaturas 1, 1.5, 2, 2.269 y 2.5, 5000 registros de calentamiento y 20 000 de medición. El control local registra tras $L^2$ propuestas de un sitio y Wolff después de un clúster. Los registros representan trabajo distinto; el informe compara el tamaño efectivo para la **energía por segundo** y guarda además sitios tocados y cambios de signo. Estos últimos no sustituyen la autocorrelación, especialmente con un grupo que casi equivale a una inversión global. El reloj depende de la máquina. La estimación de autocorrelación usa el [estimador de Geyer](https://www2.stat.duke.edu/homeweb/scs/Courses/Stat376/Papers/GeyerStatSci1992.pdf) que ya usaba la biblioteca.

[Resultados Wolff por condición](../results/lego_wolff_summary.csv) · [100 corridas](../results/lego_wolff_seeds.csv) · [Plaqueta Wolff](../results/lego_wolff_plaquette.csv) · [Muestreo uniforme por rechazo](../results/lego_uniform_rejection.csv) · [Mezcla exacta k=64](../results/lego_uniform_k64_mixture.csv).

```sh
lake build
for f in tests/*.lean; do lake env lean -DwarningAsError=true "$f" || exit; done
python -B examples/strict_attention_k4.py
python -B examples/lego_exhaustive.py --out results --exact-only
python -B examples/lego_exhaustive.py --out results
```

## 5. Resultados y decisión

- **Wolff sin campo:** los cinco núcleos enumerados en la plaqueta quedaron estacionarios a error máximo $1.2\times10^{-16}$. En las 100 corridas en malla grande, fue aproximadamente **2.3× a 15.3×** más eficiente que el flip local para la energía por segundo en esta máquina compartida. En 20×20 y $T=2.269$, $\tau_E$ fue 24.79 registros locales frente a 2.92 de Wolff; también se redujeron los sitios tocados por registro (400 → 207, mediana). Es un resultado del comparador conocido y un control positivo para la interfaz, no un algoritmo ▲AI nuevo.
- **Control con campo:** en la plaqueta el desajuste máximo de estacionariedad por usar el núcleo cero-campo con $h=0.25$ fue aproximadamente 0.13–0.69. No es un error numérico: es aplicar el núcleo fuera de su dominio.
- **Uniformidad geométrica grande:** el rechazo directo encontró 2586 grupos conexos en 10 000 intentos para 10×10 y tamaño 64. La mezcla exacta **95 % local + 5 % tamaño 64** no ganó en ninguna temperatura de las 15 corridas: sus medianas de eficiencia temporal fueron 0.075×, 0.064× y 0.087× del flip local. En 20×20 y tamaños 16 y 64 no hubo aciertos dentro del presupuesto de esta prueba del muestreador uniforme simple. No descarta otros métodos exactos; tampoco equivale a haber medido el diseño de todos los tamaños uniformes.

No se prueba utilidad de los canales de atención en un modelo real mientras falte su generador. No se infiere rendimiento en campo externo, acoplamientos nuevos ni tamaños no probados. Las conclusiones sobre ritmo de mezcla no se generalizan fuera de los observables y controles registrados.
