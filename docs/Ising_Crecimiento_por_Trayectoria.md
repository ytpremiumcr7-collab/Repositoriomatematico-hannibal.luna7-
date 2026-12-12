# Ising: crecimiento con corrección por trayectoria

Se elige sitio raíz y tamaño con una ley fija que no depende de los espines.
Se añade un vecino distinto del mismo signo, uniformemente sobre la frontera
elegible, hasta completar el grupo. Un camino truncado cuenta como permanencia;
no se vuelve a sortear. El grupo completo es un conjunto, pero la propuesta
retiene el orden en el que lo construyó.

Si la lista es L, el movimiento (s,L) ↔ (s',L) invierte los espines de esa lista.
Cada prefijo conserva su geometría y admite la misma lista después de invertir
el grupo. Con aₜ y bₜ tamaños de la frontera elegible en los estados de ida y
vuelta, se acepta con el mínimo entre 1 y
`exp(-ΔE/T) × ∏ₜ(aₜ/bₜ)`. El flujo para esa lista es
`min(π(s)qₛ(L), π(s')qₛ'(L))`, simétrico; sigue siéndolo al sumar las listas
que llevan al mismo estado. Con k=1 de probabilidad positiva y T>0, los cambios
de un solo espín dan irreducibilidad.

En cada frontera geométrica B, los miembros del grupo final G son elegibles
en ambos sentidos. Los demás invierten elegibilidad, así que
`b = |B| − a + |B ∩ G|`. Esto permite calcular el cociente sin enumerar todos
los grupos o todos los órdenes. No produce grupos uniformes. En la plaqueta
hay un ejemplo con transición corregida por trayectoria 1/16, contra 3/32 si
se acumulan primero todas las rutas y se corrige después: trabajo más barato
no garantiza mayor aceptación.

## Controles

- Aritmética racional, todos los 16 estados de un ciclo de cuatro sitios,
  224 caminos completos (128 asimétricos), con campo 0 y 1. Flujos, masa y
  estación exactos con el cociente; sin el cociente, el máximo error de
  estación es 3/82 y 1/42, respectivamente.
- En el ejecutable C++, k=1 coincide en energía y magnetización paso a paso
  con Metropolis local para la misma semilla. El modo de comprobación
  reconstruye directamente las fronteras inversas y verifica el incremento
  de energía contra su cálculo completo.
- Para Wolff con campo, se usa la propuesta reversible a campo cero y se
  acepta el cambio del factor de campo con `min(1,exp(h ΔM/T))`.

```sh
python -B examples/ising_path_report.py
python -B examples/ising_path_report.py --benchmark /tmp/ising-path-benchmark.csv --seconds .4
```

El segundo comando es un piloto, no una prueba de velocidad universal.
Compara cuatro brazos secuencialmente y en orden aleatorio reproducible,
en retículas periódicas 10×10 y 20×20, cinco semillas y condiciones
(T,h)=(2,0), (2.2,0), (2,0.25). Cada brazo se mide con el mismo presupuesto
de reloj y tras 1000 observaciones de calentamiento. Se toman observaciones
a un número fijo de intentos por brazo, no al alcanzar un trabajo acumulado
que dependa de los espines. El CSV distingue propuestas completas, aceptación,
frontera visitada, ESS de energía, magnetización y valor absoluto de
magnetización. El tiempo excluye compilación, inicialización, calentamiento
y escritura final del CSV. Las estimaciones de ESS son de cadena finita y
dependen del observable y de la máquina.

## Resultado del piloto

120 corridas. Medianas de ESS de energía por segundo, como cociente
respecto al Metropolis local de la misma condición y semilla:

| L | T | h | Hasta 4 | Hasta 8 | Wolff |
| --- | --- | --- | --- | --- | --- |
| 10 | 2.0 | 0 | 0.32× | 0.09× | 2.88× |
| 10 | 2.0 | 0.25 | 0.14× | 0.03× | 0.02× |
| 10 | 2.2 | 0 | 0.53× | 0.25× | 3.91× |
| 20 | 2.0 | 0 | 0.33× | 0.09× | 2.96× |
| 20 | 2.0 | 0.25 | 0.14× | 0.03× | 0.01× |
| 20 | 2.2 | 0 | 0.83× | 0.47× | 9.47× |

Ninguna de las dos variantes por trayectoria ganó a Metropolis local
en la mediana de energía en las seis condiciones. Con campo superaron
al brazo de Wolff corregido por aceptación, pero no al control local.
Conclusión para este piloto: el ahorro de no enumerar no alcanzó para
justificar promover el método como aceleración. No se generaliza a
otros campos, temperaturas, tamaños o propuestas de grupos.

[Registro de 120 corridas del piloto](../benchmarks/ising_path_pilot.csv).
