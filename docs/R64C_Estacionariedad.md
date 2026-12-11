# R6.4-C · Estacionariedad punto a punto

Para una fila de logits $z\in\mathbb R^n$, $n\ge 1$, escribe $p=\operatorname{softmax}(z)$,
$\mu=\sum_i p_i z_i$ y $V=\sum_i p_i(z_i-\mu)^2$. Sea $F(z)=\lambda_H H(p)$, con entropía en logaritmo natural.

$$
\boxed{\nabla F(z)=0
\quad\Longleftrightarrow\quad
\lambda_H=0\ \ \text{o}\ \ z_1=\cdots=z_n.}
$$

Es una afirmación **en cada punto**, no solo una afirmación sobre si el gradiente se anula en todo el dominio. Si $n=1$, los logits son constantes de manera automática.

El paso clave verificado en Lean es la derivada en la dirección de los propios logits:

$$
D\left[H\circ\operatorname{softmax}\right](z)[z]=-V.
$$

Como toda componente de $p$ es positiva, $V=0$ si y solo si todos los logits son iguales. Los logits constantes son máximos globales de la entropía y tienen derivada cero. Si los logits no son constantes, la derivada radial es estrictamente negativa.

También quedó probado que, para logits no constantes, $T\mapsto H(\operatorname{softmax}(z/T))$ es **estrictamente creciente** en $T>0$.

Pruebas en Lean 4.36.0 con Mathlib v4.36.0: un vector constante, el ejemplo binario no uniforme y el caso de coeficiente cero. La verificación no necesita una fórmula coordenada del gradiente.

[Módulo Lean](../MathAudit/R64CStationary.lean) · [Pruebas](../tests/R64CStationary.lean) · [Informe anterior](R64C.md)
