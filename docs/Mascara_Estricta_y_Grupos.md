# Máscara estricta, grupos de espines y rotación

## §11-A: máscara estricta, dos interfaces diferentes

Todos los logits son reales y hay $K>0$ canales si el par es válido. No se interpreta $0/0$ como una probabilidad: se define explícitamente la rama cero. Una fila con claves válidas suma uno; una fila vacía suma cero y su salida es el vector cero. Con $\lambda_H=0$ se recupera **el softmax con la misma máscara**, no el softmax sin máscara.

```text
S_i = {j : m_ij == 1}
q_ij = softmax_k(a_ijk)  if j in S_i else zeros(K)
H_ij = entropy(q_ij)   # 0 log 0 := 0
P_i(lambda) = strict_softmax(S_i, z_i - lambda * H_i)
changes_prob = lambda != 0 AND exists j,k in S_i with H_ij != H_ik
changes_output = sum_j (P_ij(lambda) - P_ij(0)) * V_j != 0
```

Lean prueba ambos iff por separado. Que $V$ sea no nulo o no constante no es suficiente: la diferencia $P^{(\lambda)}-P^{(0)}$ puede estar en el núcleo de la suma ponderada. Independencia afín de los valores **válidos** es suficiente (la diferencia de filas tiene masa total cero). También es útil cuando solo hay dos claves válidas con valores diferentes.

**Caso fijo de cuatro canales:** $z=(0,0,0,0)$, $\lambda_H=1$; los canales por clave son $(0,0,0,0)$ en claves 0 y 1, y $(\log3,0,0,0)$ en 2 y 3. Sin aprendizaje ni realimentación. Entropías: 1.386294 para 0/1 y 1.242453 para 2/3.

| Soporte válido | Valores | Salida base → penalizada | Qué separa |
| --- | --- | --- | --- |
| 0,1,2,3 | 0,1,0,1 | 0.5 → 0.5 | La distribución cambia y los valores no son constantes, pero la salida no cambia. |
| 0,2 | 0,999,1,999 | 0.5 → 0.535898385 | Las dos claves inválidas aportan exactamente cero. |
| vacío | 1,2,3,4 | 0 → 0 | No se inventan claves válidas. |
| 1 | 1,2,3,4 | 2 → 2 | Una única clave válida no puede perder masa. |

El [script de K=4](../examples/strict_attention_k4.py) comprueba estos casos y la igualdad de entropía dentro de un soporte no trivial; los [tests Lean](../tests/StrictAttention.lean) verifican además un contraejemplo exacto con cuatro claves y $V=(0,1,0,1)$.

## ▲AI: grupos conectados con Hastings

Para cada grupo geométrico $G$, el flip es una involución. Si su peso no depende de los espines, la propuesta es simétrica **aunque la ley sobre grupos no sea uniforme**. La aceptación es $\min(1,e^{-\beta\Delta E})$; que se cancele el *cociente de propuesta* no significa que la aceptación sea uno. Para flip global, $\Delta E=+2\sum_i h_i s_i$ si $E=-\sum J_{ij}s_is_j-\sum_i h_i s_i$. A campo cero cambia el signo, no la energía. El [bloque Lean](../MathAudit/InvolutiveProposal.lean) conecta una mezcla finita de involuciones al núcleo MH previo.

No confundir invariancia con convergencia desde cualquier inicio. Aquí, a temperatura positiva, el tamaño uno tiene masa positiva y permite conectar todo el espacio de espines; se puede agregar un paso perezoso explícito para garantizar aperiodicidad cuando haga falta. A temperatura infinita y solo flips de un sitio, por ejemplo, el paseo cambia la paridad a cada paso.

**Dos realizaciones claramente separadas:**

- **Uniforme exacta** para tamaños $k\le4$. En mallas periódicas se enumeran los grupos conexos de tamaño $k$ que contienen el origen, se elige uno uniformemente y se traslada a un origen uniforme. Cada grupo aparece con exactamente $k$ raíces que lo generan, de modo que la ley final es uniforme. En la plaqueta se enumera directamente.
- **Variante de crecimiento, no uniforme** si $k>4$: se parte de un sitio uniforme y se toma uno de los vecinos en la frontera geométrica hasta alcanzar $k$. No se consultan los espines durante el crecimiento. Conserva la simetría y Gibbs, pero **no se ha ejecutado** el criterio original de uniformidad para esos tamaños. Los brazos con $K_{\max}=16,64$ combinan ambos selectores; no se presentan como prueba contra el diseño uniforme exacto.

**Medición:** 24 configuraciones (4 topes × 3 temperaturas × 2 mallas), cinco semillas cada una: **120 corridas**. $T=1,1.5,2$; no extrapola al intervalo completo propuesto. Mallas periódicas 10×10 y 20×20, $J=1,h=0$, 5000 registros de calentamiento y 20 000 medidos. Un registro usa un número fijo de propuestas para que los sitios tocados esperados estén cerca de una malla completa; el CSV conserva el costo real y el reloj. El control de esta tanda es $K_{\max}=1$, es decir, flip forzado de un sitio, no la variante de redibujado uniforme del informe previo. El reloj incluye selección de grupos y aceptación. La estimación de autocorrelación reutiliza la [convención de secuencias iniciales de Geyer](https://www2.stat.duke.edu/homeweb/scs/Courses/Stat376/Papers/GeyerStatSci1992.pdf); las trazas constantes no tienen una $\tau$ estimable.

**Resultado:** balance y estacionariedad en la plaqueta (máximo error $1.2\times10^{-16}$); el flip global sí reduce la autocorrelación de magnetización en esa plaqueta, pero el brazo que lo incluye no reduce la de energía. En las mallas, **ninguna variante pasa 0.8** frente a $K_{\max}=1$ por sitios tocados ni por reloj. A 10×10 y $T=2$, el brazo uniforme exacto de tope 4 igualó los 13 cambios de signo del control pero tuvo autocorrelación de energía de 15.96 vs 4.55 registros y costo ajustado por reloj de 2.85×. El brazo de tope 64 en 20×20 y $T=1$ tuvo seis cambios de signo totales y, aun así, un reloj ajustado ≈1632× mayor que el control para energía; cuatro de cinco trayectorias tenían una autocorrelación estimable. No hay evidencia de aceleración ni de mezcla global rápida para las variantes medidas.

[Datos de plaqueta](../results/ising_group_plaquette.csv) · [Resumen](../results/ising_group_summary.csv) · [120 corridas por semilla](../results/ising_group_seeds.csv).

```sh
python -B examples/strict_attention_k4.py
python -B examples/ising_groups_report.py --out results
```

## Decisión sobre el giro

No usar todavía el giro para abrir un lote de decenas de hipótesis. §11-A ya tiene una interfaz y un testigo de salida, pero falta elegir un generador real de canales si se desea evaluar utilidad en un modelo. Para ▲AI, guardar el grupo geométrico como control negativo y distinguir la uniforme de tamaño grande, no medida, de la variante medida. Si el siguiente objetivo es un muestreador mejor, elegir **una** propuesta dependiente de los espines con probabilidad reversa o una prueba de balance disponible, y exigir mejora por costo además de visitas a ambas fases. Un movimiento global puede quedar como control de simetría, no como prueba de aceleración. Si se explora la retícula, empezar por una rotación piloto con deduplicación por interfaz; no asumir los conteos de huecos ni probabilidades de encontrar hubs sin inventario.
