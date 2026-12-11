# Bloques reutilizables y pruebas de composición

## §4 y §5: recurrencias antes que optimizadores

- **Varianza afín:** si $v_{t+1}=a v_t+c$ y $V=aV+c$, entonces $v_t-V=a^t(v_0-V)$. Para $|a|<1$, $v_t$ converge a $V$. Con $a=(1-\alpha)^2$, $c=2\alpha\eta T$, $0<\alpha<2$, esto certifica el límite de la **recurrencia de varianza del caso libre**, no de la dinámica con gradiente ni de su distribución estacionaria. La recurrencia requiere que no haya término de covarianza con la innovación.
- **Momentos de Adam:** desde cero y con entrada constante $g$, el momento es $(1-\beta^t)g$. La corrección devuelve exactamente $g$ si $\beta^t\ne1$; se reutiliza con la entrada $g^2$ para el segundo momento. No prueba convergencia de Adam ni insesgadez con gradientes arbitrarios.

Código: [FiniteChecks](../MathAudit/FiniteChecks.lean).

## §6, §8, §9, §10, §11 y §13: de puntuaciones a mezclas

- **Gram:** para cualesquiera características reales finitas, $u^\top G u=\sum_k(\sum_i u_i x_{ik})^2\ge0$, incluida una dimensión de características vacía. Los campos pueden entrar como características concatenadas; no es necesario fijar cómo se obtienen.
- **Softmax de Gram:** para *cualquier* matriz simétrica de puntuaciones $z$, con $D_i=\sum_j e^{z_{ij}}$, se cumple $D_iP_{ij}=D_jP_{ji}$. Las masas $D_i$ son estacionarias en conjunto, y $P$ es simétrica **si y solo si** todas son iguales. Dividirlas por su suma positiva da una distribución estacionaria. La prueba de composición ejecuta este lema sobre un Gram, y el caso $G=\operatorname{diag}(0,1)$ refuta que softmax conserve siempre la simetría.
- **Energía:** las razones $P_i/P_j=e^{z_i-z_j}$ eliminan el denominador. Con contenido igual y penalización positiva por energía, una energía menor implica estrictamente mayor probabilidad; no se afirma el mismo orden si el contenido cambia.
- **Juego mixto:** mezclar filas que suman uno conserva la suma. Contra columnas puras, el mínimo no puede superar $1/n$, y una mezcla alcanza esa cota exactamente cuando resulta uniforme. Un ejemplo con las filas $(3/4,1/4)$ y $(1/4,3/4)$ muestra que la mezcla puede alcanzar la cota sin fila uniforme. Para cualquier mezcla del segundo jugador, su pago es un promedio de los pagos de columna; una columna pura que minimiza alcanza ese mínimo. No se afirma que exista un equilibrio uniforme para toda matriz.

Código: [KernelComposition](../MathAudit/KernelComposition.lean). Reutiliza el softmax de §11; conserva los enunciados anteriores de reindexación, cancelación y estabilización.

## §7, §12 y §14: bloques algebraicos

- Se comprueban las nueve relaciones de Clifford para las tres matrices explícitas con firma $(+,-,-)$; repetir la temporal como una espacial ya falla en el cuadrado.
- Un conmutador se anula exactamente cuando los operandos conmutan. Una matriz escalar conmuta con toda matriz; se verifica, además, un Hamiltoniano no escalar que sí conmuta con un estado. La conjugación conserva productos y traza si el par tiene $UV=I$, y conserva autoadjunción en la forma $U^*MU$. Esto no afirma que se haya formalizado la derivada de la exponencial matricial para este modelo.
- Se comprueba la identidad algebraica de Bayes a partir de las masas marginales y conjunta. La interpretación en términos de ambos condicionales por cociente requiere ambas masas marginales positivas.

Código: [AlgebraicChecks](../MathAudit/AlgebraicChecks.lean).

## §1 y §15: distinguir umbrales de hipótesis estadísticas

- Con el mismo denominador positivo $n$, una diferencia de al menos $d$ puntos porcentuales equivale a $100b+dn\le100a$ en números naturales. Para 50 observaciones, los cortes de 2 y 5 puntos requieren 1 y 3 aciertos netos.
- Para **50 Bernoulli independientes con probabilidad $1/2$**, el corte unilateral exacto de nivel $5\%$ es 32. Lean comprueba la suma finita de coeficientes binomiales con aritmética entera y monotonía; los casos 31 y 32 están separados explícitamente. No se reutiliza ese corte cuando el nulo no es $1/2$ ni con observaciones dependientes: la probabilidad por coordenada de §1 no implica independencia.

[Pruebas de composición y auditoría de dependencias lógicas](../tests/Composicion.lean). El criterio de aceptación para un bloque es que se pueda importar, combinar con los anteriores y comprobar en casos límite, sin ampliar las hipótesis para que la prueba sea más cómoda.
