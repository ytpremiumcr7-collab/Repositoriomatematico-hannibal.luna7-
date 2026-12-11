# §1 · Probabilidad discreta con radio real

Para $q\ge1$ entero, un centro fijo $b\in\mathbb Z_q$ y un radio $\tau\in\mathbb R$:

$$
\boxed{\Pr[d_q(A,b)\le\tau]=
\begin{cases}
0, & \tau<0,\\[2pt]
\displaystyle\frac{\min(q,\,2\lfloor\tau\rfloor+1)}{q}, & \tau\ge0,
\end{cases}}
$$

donde $A$ es uniforme en los $q$ residuos. El radio se compara en $\mathbb R$ y la probabilidad obtenida es un racional exacto. El piso en el caso no negativo se justifica porque cada distancia discreta es un entero.

El **primer radio con probabilidad uno** es exactamente $\lfloor q/2\rfloor$:

$$
\Pr[d_q(A,b)\le\tau]=1\quad\Longleftrightarrow\quad \tau\ge\lfloor q/2\rfloor.
$$

Los tests incluyen $\tau=-1/4$, $\tau=9/2$ en módulo 17 con centro 7, y los dos lados de la saturación en módulo 16 ($\tau=15/2$ y $\tau=8$). El teorema para radios enteros y sus corolarios se conservan.

[Módulo Lean](../MathAudit/UniformToroidalReal.lean) · [Pruebas](../tests/UniformToroidalReal.lean) · [Caso entero](UniformToroidal.md)
