# ▲AI: comparación de MH con propuesta de campo medio

## Interfaz

Campo medio homogéneo para $J=1,h=0$: $m=\tanh(\beta d m)$, donde $d=2$ en la plaqueta de cuatro enlaces y $d=4$ en los toros periódicos 10×10 y 20×20. Se congeló la raíz positiva cuando existe, cero si $\beta d\le1$, y se preservó soporte numérico en ambos signos. No se actualiza $m$ durante la cadena. Mismo Gibbs objetivo para todos los métodos.

```text
q_i(s') = (1 + m*s') / 2                       # s' = -1 o +1
log_ratio = -beta*(E(new)-E(old)) + log(q_i(old_i)) - log(q_i(new_i))
accept = min(1, exp(log_ratio))
```
Si se redibuja el mismo espín no se cambia de estado. Se elige un sitio uniforme con reemplazo. El control MH redibuja uniforme $q=1/2$; **no** es el control de flip forzado. Gibbs redibuja según la condicional exacta y no usa rechazo de Hastings. El resultado solo vale para esta pieza: propuesta **local, fija y homogénea**, no para un muestreador de bloques ni para toda aproximación de campo medio.

## Verificación y medición

- **Plaqueta:** se enumeran los 16 estados, se comprueban filas, balance detallado y estado estacionario a tolerancia $10^{-12}$. La media se calcula contra la Gibbs enumerada; $\tau_{\rm int}$ por propuesta resulta de resolver la ecuación de Poisson del operador finito, no de estimar una trayectoria.
- **Toros:** 10×10 y 20×20, $T=1,1.5,2$; cinco semillas por método, dos inicios positivos, dos negativos, uno aleatorio. 10 000 barridos de calentamiento y 100 000 registrados por semilla. Un barrido son $L^2$ propuestas; se mide energía por sitio y magnetización al terminar cada barrido. Se comparan con Gibbs **estimado** en la misma malla, no con una referencia exacta de equilibrio para esas mallas.
- **Métricas:** energía media, varianza de las cinco medias, $\langle|M|\rangle$, cambios de signo, $\tau_{\rm int}=1/2+\sum_{k\ge1}\rho_k$ con [secuencia inicial positiva monótona de Geyer](https://www2.stat.duke.edu/homeweb/scs/Courses/Stat376/Papers/GeyerStatSci1992.pdf) y medianas entre semillas; reloj de simulación después de calentamiento y total; cambios/propuestas y aceptación condicional a proponer un cambio (uno para Gibbs por construcción). Un registro constante no da una $\tau_{\rm int}$ estimable. Una $\tau_{\rm int}$ corta **dentro de una fase** no implica mezcla global.
- **Tolerancia operativa:** tres ventanas consecutivas, no solapadas, de 5000 barridos dentro de ±1 % de la media de las otras semillas de Gibbs. Es el primer cumplimiento de una regla descriptiva, no tiempo de convergencia certificado. Fuera de este experimento, si la referencia está cerca de cero hace falta una tolerancia absoluta o una escala de energía fijada de antemano.
- **Criterios:** error de energía de 1 % y $\tau_E^{\rm AI}/\tau_E^{\rm MH\,uniforme}\le0.8$, por separado. Un fallo de la tolerancia de una corrida no prueba sesgo asintótico. Tampoco la media de energía prueba que sea la misma distribución. La simetría de espín y las trazas de magnetización sirven de control adicional.

Resultados: [plaqueta](../results/ising_mh_plaquette.csv) · [resumen por configuración](../results/ising_mh_summary.csv) · [90 corridas por semilla](../results/ising_mh_seeds.csv).

```sh
python -B examples/ising_mh_report.py --out results
```
El programa requiere Python con NumPy y un compilador C++17; los tiempos de reloj dependen de la máquina. Los CSV registran por separado el tiempo de reloj con y sin calentamiento.

## Resultado

La propuesta local **no pasa** el umbral de aceleración. En la plaqueta la mayor discrepancia de estacionariedad de los tres métodos fue $5.6\times10^{-17}$. A $T=1$, la media exacta total es −3.601651 y las autocorrelaciones de energía por propuesta fueron 10.92 (MH uniforme), 143.37 (▲AI) y 5.61 (Gibbs). Las razones ▲AI/uniforme de la plaqueta, para $T=1,1.5,2$, fueron 13.13, 2.68 y 1.00: a $T=2$ el campo medio de la plaqueta se reduce a la propuesta uniforme.

| Malla | T | Energía/sitio, ▲AI | Energía/sitio, Gibbs estimado | τ de energía, ▲AI / uniforme | Error relativo de la media ▲AI |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10×10 | 1.0 | −1.99764 | −1.99713 | 2.34 | 0.026 % |
| 10×10 | 1.5 | −1.95104 | −1.95104 | 4.29 | 0.0002 % |
| 10×10 | 2.0 | −1.74921 | −1.74545 | 5.64 | 0.215 % |
| 20×20 | 1.0 | −1.99626 | −1.99714 | 877.30 | 0.044 % |
| 20×20 | 1.5 | −1.94959 | −1.95116 | 3.71 | 0.081 % |
| 20×20 | 2.0 | −1.74519 | −1.74559 | 5.00 | 0.023 % |

Las seis medias observadas pasan la tolerancia descriptiva del 1 %; ninguna pasa 0.8. A 10×10 y $T=2$, ▲AI tuvo $	au_E=43.86$ barridos vs 7.78 para MH uniforme y 5.26 para Gibbs, tiempo mediano de 0.228 s vs 0.222 s y 0.164 s, aceptación condicionada de 56.1 % vs 7.9 % para MH uniforme y **cero** cambios de signo vs 97 para MH uniforme y 71 para Gibbs. Aceptar más de las propuestas de cambio no compensó proponer cambios distintos y visitar peor las fases. En 20×20 $T=1$, la razón 877.30 es una estimación de las corridas, no un valor asintótico exacto. Los CSV incluyen la variabilidad por semilla, cambios efectivos y ventanas de tolerancia. Resultado: archivar la variante local de sesgo fijo como intento de aceleración, conservarla como control negativo y preservar la interfaz MH.

## Encaje con los lemas

La misma interfaz MH preserva Gibbs, pero no garantiza rapidez. Por arista, con $r=e^{-\beta\Delta E}$, la probabilidad de flip condicionada al sitio tiene forma $\min(q,r(1-q))$. El promedio de ese mínimo con el de sesgo opuesto no excede $\min(1/2,r/2)$. Es una desigualdad local verificada en Lean, no por sí sola una comparación experimental de tiempos. El [módulo de composición](../MathAudit/LegoComposition.lean) también prueba la invariancia de entropía bajo cualquier permutación finita, incluso con probabilidades cero, y la forma iff matricial de §11-A sin exigir más de una clave.

**Consecuencia matemática para reutilizar (no formalizada en Lean aquí).** Con campo externo cero, invertir todos los espines transforma el núcleo de sesgo fijo en el de sesgo opuesto. Para un observable par (energía, magnetización absoluta) ambos tienen la misma varianza asintótica estacionaria. Su promedio tiene cada transición fuera de la diagonal acotada por el MH uniforme, por la desigualdad local anterior. En funciones de media cero, la forma de Dirichlet del uniforme domina así a la del promedio. Para un observable centrado $f$, la forma de la inversa de $A=I-P$ es $\langle f,A^{-1} f\rangle_\pi=\sup_g(2\langle f,g\rangle_\pi-\langle g,Ag\rangle_\pi)$; aumenta al reducir $A$ y es convexa en $A$. Por tanto, en una cadena finita irreducible con estas propuestas de soporte completo, la varianza asintótica de esos observables **por propuesta** no mejora frente al uniforme. Esto no compara propuestas de bloque, campos externos, observables impares ni autocorrelaciones medidas por barrido.
