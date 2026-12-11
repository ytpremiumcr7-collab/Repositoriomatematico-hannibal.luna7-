# Tres interfaces que admitían resultados más fuertes

## ▲AI · Una propuesta reversible se puede reutilizar con otro objetivo

Sea $Q$ una propuesta reversible respecto a una masa positiva $p$. Si el objetivo nuevo es proporcional a $p(i)w(i)$ con $w>0$, entonces el cociente de Hastings, en transiciones con propuesta positiva, se reduce a $w(j)/w(i)$: el balance detallado de $Q$ con $p$ cancela todo lo demás. Lean prueba la fórmula de la transición fuera de la diagonal y la estacionariedad del núcleo corregido; la masa puede estar sin normalizar. No exige propuesta simétrica ni calcular la probabilidad de generar cada grupo.

```text
base:      p(i) Q(i,j) = p(j) Q(j,i)
objetivo:  pi(i) ∝ p(i) w(i)
aceptar:   min(1, w(j)/w(i))
energía adicional U: w(i) = exp(-beta * U(i))
aceptar:   min(1, exp(-beta * (U(j) - U(i))))
```

**Encaje con §8 y §13.** Las filas softmax de un Gram simétrico ya eran reversibles respecto a las masas originales $D_i$. Lean compone ahora ambos bloques: ese mismo núcleo puede proponerse para un objetivo proporcional a $D_iw_i$ y corregirse solo por $w_j/w_i$. Si se centran los logits, hay que recuperar los $D_i$ originales, no usar la masa centrada aislada.

**Aplicación:** se propone el grupo usual de Wolff sin campo, y se corrige solo por el campo $U(s)=-h\sum_i s_i$. Sin esa corrección ya se había observado un fallo. En la plaqueta, enumeré el núcleo completo para seis pares de temperatura/campo. El error de estacionariedad baja de **0.0125–0.2165** a **como máximo 1.2 × 10⁻¹⁶**. El control con $h=0$ se reutiliza, no se proclama un algoritmo Wolff nuevo.

**Rendimiento:** 120 corridas con cinco semillas, 10×10 y 20×20, $T=2,2.269$ y $h=0.02,0.10,0.25$, con 5000 registros de calentamiento y 20 000 medidos. Comparación con MH local sobre la misma energía, muestras efectivas de energía por segundo. El corrector ganó en **una de doce condiciones**, 10×10, $T=2.269,h=0.02$ (≈3.49× en esta máquina); en varias condiciones de campo mayor quedó muy por debajo del local. En 20×20 y $T=2.269,h=0.02$ dio ≈0.26× para energía aunque la estimación para magnetización favoreció al grupo. No extrapolar a condiciones sin mezcla suficiente: las diferencias entre cadenas atrapadas en fases y las enormes estimaciones de ventaja en magnetización no son certificaciones de mezcla. Un clúster grande puede pagar un costo de campo grande, aun cuando el balance sea exacto.

[Plaqueta](../results/field_tilt_plaquette.csv) · [Resumen](../results/field_tilt_summary.csv) · [Semillas](../results/field_tilt_seeds.csv).

## §11-A · Del contraejemplo a una salida que siempre detecta el cambio

En una fila de soporte válido fijo y no vacío, fije logits $z$, penalizaciones $H$ y valores escalares $V$. El promedio ponderado de $V$ por $\operatorname{softmax}_S(z-tH)$ tiene derivada $-\operatorname{Cov}_t(H,V)$ respecto a $t$. Esto dice **cuándo cambia localmente una lectura**, no solo las probabilidades. El signo no es universal para valores arbitrarios.

Si se adjunta **un único canal de lectura igual a $H$**, la derivada pasa a ser $-\operatorname{Var}_t(H)$: esa lectura es estrictamente decreciente para todo coeficiente real si $H$ toma dos valores distintos entre las claves válidas. No hace falta independencia afín de todos los vectores $V_j$, ni modificar los demás canales. La garantía no aplica a la salida original si ese canal no está presente, ni da una cota inferior uniforme sobre el tamaño del efecto sin hipótesis adicionales. Como canal de diagnóstico no necesita ser consumido por la capa siguiente. Todavía falta el generador de canales auxiliares para datos reales; la garantía prueba sensibilidad, no calidad.

```text
P_t = strict_softmax(S, z - t*H)
readout(V,t) = sum_j P_t[j]*V[j]
d/dt readout(V,t) = -Cov_{P_t}(H,V)
d/dt readout(H,t) = -Var_{P_t}(H)
```

## §11-B2 · Resolver el punto fijo no es iterar la regla

Bajo el extremo inferior positivo del intervalo invariante ya construido, la continuidad da existencia **para cualquier signo del coeficiente y sin contracción**. Con coeficiente no positivo, el mapa es no creciente en temperaturas positivas y hay un **único** punto fijo positivo, también sin contracción. Además, el residuo certifica la distancia a la solución:

```text
f(T_star) = T_star
lambda_H <= 0, T > 0  ==>  abs(T - T_star) <= abs(T - f(T))
```

Esto abre **bisección en $T-f(T)$**, que es estrictamente creciente, en vez de exigir convergencia a la actualización directa. El ejemplo $z=(0,1),T_0=70,\lambda_H=-100$ tiene extremo inferior positivo y punto fijo único, pero las iteraciones desde 70 alternan entre los intervalos disjuntos [0.68,0.74] y [19,22]. El [certificado racional](../examples/b2_two_cycle_certificate.py) acota las imágenes de los extremos con series e intervalos exactos; combinado con la monotonía demostrada en Lean, da no convergencia. No se basa en ver unas cuantas iteraciones de coma flotante ni se presenta como verificación de este certificado dentro de Lean. Para coeficiente positivo siguen separados el resultado previo de convergencia al menor punto fijo y la unicidad bajo contracción.

## Decisiones para el siguiente encaje

- Si se quiere un muestreador de Ising con campo competitivo, no basta quitar el sesgo en equilibrio: se necesita una propuesta sensible al campo o una mezcla de núcleos que conserve Gibbs y se evalúe por observables. El corrector obtenido sirve de interfaz y control exacto.
- Para §11-A, elegir si la entropía leída será solo diagnóstica o una característica que consumirá la siguiente capa. Si no se toca la arquitectura, medir covarianza del valor original en lugar de prometer no cancelación.
- Para §11-B2, decidir si el objetivo es calcular la raíz o reproducir una dinámica física concreta: son problemas distintos.
- En el resto de la biblioteca, mantener formuladas las simetrías como iff donde correspondan; no asumir que una pérdida euclidiana representa a la modular, que energía media prueba mezcla, ni que una identidad algebraica certifica un modelo físico o un ensayo de seguridad.

```sh
python -B examples/b2_two_cycle_certificate.py
python -B examples/reversible_field_report.py --out results --exact-only
```
