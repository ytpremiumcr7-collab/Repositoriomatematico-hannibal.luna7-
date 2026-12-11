# Ecuaciones corregidas — referencia limpia

## §1 — Métrica τ-accuracy

**Corrección.** Primero se reduce la diferencia módulo $q$. Si $q,n\ge1$ y $\tau\ge0$, el azar uniforme discreto no es en general $1/2$ ni $2\tau/q$. Si $\tau<0$, la probabilidad es cero.

$$
\begin{aligned}
r_q(a,b)&=(a-b)\bmod q,\qquad 0\le r_q(a,b)<q,\\
d_q(a,b)&=\min\{r_q(a,b),q-r_q(a,b)\},\\
\mathrm{Acc}(n,\tau)&=\frac1n\sum_{i=1}^n\mathbf1[d_q(\hat s_i,s_i)\le\tau],\\
P_{\mathrm{uniforme}}(q,\tau)&=\frac{\min\{q,2\lfloor\tau\rfloor+1\}}{q}.
\end{aligned}
$$

[Lean: fórmula general, radio real y umbral de saturación](UniformToroidalReal.md).

## §2 — Generación LWE

**Corrección.** Se elige una distribución sobre $\mathbb Z$ y luego se reduce módulo $q$. Redondear una normal continua no da en general la misma masa que una gaussiana discreta. El error realizado no es una entrada observada.

$$
\begin{aligned}
&A\in\mathbb Z_q^{m\times n},\quad s\in\mathbb Z_q^n,\quad b=As+e\bmod q,\qquad \sigma>0,\\
&e_i=\operatorname{round}(X_i),\quad X_i\sim\mathcal N(0,\sigma^2)
\qquad\text{o bien}\qquad
\Pr(e_i=k)=\frac{\exp(-k^2/(2\sigma^2))}
{\sum_{\ell\in\mathbb Z}\exp(-\ell^2/(2\sigma^2))}.
\end{aligned}
$$

## §3 — R3.3 · Langevin sin inercia

**Corrección.** La pérdida usa representantes reales de $A,b$ y no requiere conocer $e$. Es una relajación euclídea, no la pérdida modular. En el modelo **sin reducción** $b=As_\star+e$, y con rango columna completo, su minimizador es $s_\star+(A^\top A)^{-1}A^\top e$; puede coincidir con $s_\star$ si $A^\top e=0$.

$$
\begin{aligned}
L_{\mathrm{eucl}}(x)&=\|Ax-b\|_2^2,\qquad \nabla L_{\mathrm{eucl}}(x)=2A^\top(Ax-b),\\
x_{t+1}&=x_t-\eta\nabla L_{\mathrm{eucl}}(x_t)+\sqrt{2\eta T}\,\xi_t,
\qquad \xi_t\sim\mathcal N(0,I).
\end{aligned}
$$

Por ejemplo, $A=3$, $x=6$, $b=1$, $q=17$ dan residual modular cero y pérdida euclídea $289$. [Lean: contraejemplo y condición exacta del mínimo](R33_Residual.md).

## §4 — SGHMC · Baseline con inercia

**Corrección.** En esta convención con gradiente exacto, el ruido lleva $\sqrt{\alpha}$. En el caso libre escalar con ruido i.i.d. de varianza uno y $0<\alpha<2$, omitir ese factor multiplica la varianza estacionaria por $1/\alpha$.

$$
\begin{aligned}
v_{t+1}&=(1-\alpha)v_t-\eta\nabla L(x_t)+\sqrt{2\alpha\eta T}\,\xi_t,\qquad
x_{t+1}=x_t+v_{t+1},\\
\operatorname{Var}(v)&=\frac{2\alpha\eta T}{1-(1-\alpha)^2}\quad\text{en el caso libre}.
\end{aligned}
$$

[Lean: §4: recurrencia y convergencia de la varianza libre](Composicion_Lean.md).

## §5 — Adam

**Corrección.** Se conserva la actualización estándar; con $m_0=v_0=0$, $0\le\beta_1,\beta_2<1$ y $\epsilon>0$.

$$
\begin{aligned}
m_{t+1}&=\beta_1m_t+(1-\beta_1)g_t,\qquad
v_{t+1}=\beta_2v_t+(1-\beta_2)g_t^{\odot2},\\
\hat m_{t+1}&=\frac{m_{t+1}}{1-\beta_1^{t+1}},\qquad
\hat v_{t+1}=\frac{v_{t+1}}{1-\beta_2^{t+1}},\\
x_{t+1}&=x_t-\eta\frac{\hat m_{t+1}}{\sqrt{\hat v_{t+1}}+\epsilon}.
\end{aligned}
$$

[Lean: §5: corrección exacta de momentos para entrada constante](Composicion_Lean.md).

## §6 — ▲AD · Atención gaussiana

**Corrección.** Una penalización posicional fija no es equivariante respecto a permutaciones arbitrarias de los elementos. La versión semántica es compatible con reordenar el conjunto si los descriptores $x_i$ y los tensores $Q,K,V$ se permutan juntos y los descriptores no incorporan un orden fijo.

$$
\begin{aligned}
z_{ij}^{\mathrm{pos}}&=\frac{Q_iK_j^\top-\lambda(i-j)^2}{\sqrt{d_k}},\\
z_{ij}^{\mathrm{sem}}&=\frac{Q_iK_j^\top-\|x_i-x_j\|^2/(2\sigma^2)}{\sqrt{d_k}},\qquad \sigma>0,\\
P_{ij}&=\operatorname{softmax}_j(z_{ij}),\qquad y_i=\sum_jP_{ij}V_j.
\end{aligned}
$$

[Lean: reindexación conjunta de puntuaciones y valores, y contraejemplo del sesgo posicional fijo](Mapa_de_comprobaciones.md).

## §7 — ▲E · GNN espinorial

**Corrección.** Estas matrices $2\times2$ representan la firma $(+,-,-)$. Repetir $\gamma^0$ como $\gamma^3$ no extiende esa representación a $(+,-,-,-)$: ni el cuadrado ni la anticonmutación requeridos se conservan. Los coeficientes de contracción $c_{uv}^{\mu}$ deben especificarse para fijar el modelo.

$$
\begin{aligned}
\gamma^0&=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\quad
\gamma^1=\begin{pmatrix}0&i\\i&0\end{pmatrix},\quad
\gamma^2=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\\
\{\gamma^\mu,\gamma^\nu\}&=2\eta^{\mu\nu}I_2,\qquad \eta=\operatorname{diag}(1,-1,-1),\\
h_v^{(\ell+1)}&=\sigma_{\mathbb C}\!\left(\sum_{u\in\mathcal N(v)}\sum_{\mu=0}^2
c_{uv}^{\mu}\gamma^\mu W_{uv}h_u^{(\ell)}\right).
\end{aligned}
$$

[Lean: §7: relaciones de Clifford de las matrices explícitas](Composicion_Lean.md).

## §8 — ▲P · Atención de campo

**Corrección.** Usando potenciales electromagnéticos, el campo eléctrico incluye $-\partial_t\mathbf A$. El Gram real es simétrico y semidefinido positivo; normalizarlo con softmax por filas no conserva en general su simetría.

$$
\begin{aligned}
G_{ij}&=\mathbf E_i\cdot\mathbf E_j+\mathbf B_i\cdot\mathbf B_j,\quad
P_{ij}=\operatorname{softmax}_j(G_{ij}/\sqrt{d_k}),\quad y_i=\sum_jP_{ij}V_j,\\
\mathbf B&=\nabla\times\mathbf A,\qquad
\mathbf E=-\nabla\phi-\partial_t\mathbf A.
\end{aligned}
$$

[Lean: §8: balance detallado y simetría exactamente cuando coinciden las masas](Composicion_Lean.md).

**Con máscara simétrica:** en filas con masa positiva, las leyes estacionarias son proporcionales a la masa de fila dentro de cada componente. La ley uniforme es estacionaria exactamente cuando esa masa es constante por componente, no necesariamente entre componentes. [Demostración y contraejemplo](Contrastes_y_Componentes.md).

## §9 — R5.5 · Atención con incertidumbre

**Corrección.** El producto exterior tiene rango a lo sumo uno. Si $\Delta p$ es constante, el término se cancela **dentro del softmax de cada fila**, no necesariamente en la matriz. Con $d_k>0$, la distribución en la fila $i$ cambia si y solo si $\Delta x_i\ne0$ y $\Delta p$ no es constante; no se necesita que $\Delta x$ varíe entre filas. La cota de Heisenberg requiere observables conjugados.

$$
z_{ij}=\frac{Q_iK_j^\top-\Delta x_i\Delta p_j}{\sqrt{d_k}},
\qquad P_{ij}=\operatorname{softmax}_j(z_{ij}),\qquad y_i=\sum_jP_{ij}V_j.
$$

[Lean: caracterización exacta por fila y para todas las filas](Mapa_de_comprobaciones.md).

## §10 — R4.5 · Energía de Boltzmann y juego mixto

**Corrección.** Con el signo $-\beta E_{ij}$, la energía no negativa favorece proximidad, manteniendo fijo el término de contenido. Si $P$ tiene $n$ columnas y sus filas suman uno, $\max_i\min_j P_{ij}\le1/n$; se alcanza esa cota si hay una fila uniforme. El valor mixto es otro objetivo, no una garantía de mejora ni de ausencia de degeneración.

$$
\begin{aligned}
E_{ij}&=\|x_i-x_j\|^2,\qquad \beta=(k_BT)^{-1}>0,\\
P_{ij}&=\operatorname{softmax}_j\!\left((Q_iK_j^\top-\beta E_{ij})/\sqrt{d_k}\right),
\qquad y_i=\sum_jP_{ij}V_j,\\
v(P)&=\max_{u\in\Delta_m}\min_{w\in\Delta_n}u^\top Pw.
\end{aligned}
$$

[Lean: §10: razón de probabilidades y techo del juego mixto](Composicion_Lean.md).

## §11 — R6.4 · Entropía y atención

**Corrección.** Restar una entropía constante a todos los logits de una fila no cambia el softmax. La penalización por par (**A**) sigue pendiente de definir $p_{ij}$. Las vías **B** y **C** son distintas: una cambia la temperatura; la otra cambia la función objetivo.

$$
\begin{aligned}
H(p)&=-\sum_jp_j\log p_j,\qquad S=\operatorname{softmax},\\
T_{\mathrm{B1}}&=T_0+\lambda_H H(S(z)),\qquad P_{\mathrm{B1}}=S(z/T_{\mathrm{B1}}),\\
T^{(0)}&=T_0,\quad T^{(k+1)}=T_0+\lambda_H H(S(z/T^{(k)})),
\qquad P_{\mathrm{B2}}=S(z/T^\ast)\ \text{si}\ T^{(k)}\to T^\ast>0,\\
\mathcal L_{\mathrm{total}}&=\mathcal L_{\mathrm{tarea}}+\lambda_H\sum_i H(P_{i\cdot}).
\end{aligned}
$$

[Lean: B2](R64B_Cuantitativo.md). Si $T_0>0$ y $\lambda_H\ge0$, la iteración desde $T_0$ converge al menor punto fijo del intervalo invariante **sin** exigir contracción. La contracción da unicidad bajo las condiciones comprobadas. [Lean: C](R64C_Estacionariedad.md). En cada punto el gradiente euclidiano del término por fila se anula exactamente si $\lambda_H=0$ o los logits de esa fila son constantes.

**Ruta A (definición revisada).** Con soporte válido fijo y logits fijos, restar la entropía de la fila no cambia su distribución, ni siquiera tras varias iteraciones. [Lean: soporte, respaldo uniforme explícito y punto fijo en un paso](Interfaces_AI_R64A.md). Si en cambio se normalizan logits auxiliares sobre canales para cada par consulta–clave, la fila sin máscara cambia exactamente cuando el coeficiente es no nulo y no todas las entropías por clave coinciden. [Lean: caracterización y razones de probabilidades](Campo_Medio_y_Entropia_por_Par.md).

**Máscara estricta.** En la variante por par solo las claves válidas pueden cambiar la distribución. Una fila vacía tiene pesos y salida cero. Aun con valores no constantes, un cambio de pesos no garantiza un cambio de salida: lo decide la suma ponderada de sus diferencias. [Lean y ejemplo de cuatro canales](Mascara_Estricta_y_Grupos.md).

## §12 — ▲AE · Evolución por conmutador

**Corrección.** Un Hamiltoniano escalar conmuta con toda matriz. Un Hamiltoniano hermitiano no escalar permite, pero no garantiza, una evolución no trivial: para el estado dado se requiere $[H,M]\ne0$ en la derivada inicial.

$$
H=H^\ast,\quad [H,M]=HM-MH,\quad
U=e^{-i\delta H/\hbar},\quad M_{t+\delta}=U^\ast M_tU,\quad
\dot M=\frac{i}{\hbar}[H,M].
$$

[Lean: §12: conmutación y conjugación](Composicion_Lean.md).

## §13 — Softmax estable

**Corrección.** Restar el máximo no cambia las probabilidades en aritmética exacta. Para logits finitos y un vector no vacío evita exponentes positivos, pero no elimina todos los errores de redondeo o subdesbordamiento.

$$
z_{\max}=\max_j z_j,\qquad
P_i=\frac{\exp(z_i-z_{\max})}{\sum_j\exp(z_j-z_{\max})}.
$$

[Lean: invariancia por una traslación común](R64C.md).

[Lean: cada exponencial centrada está en $(0,1]$ y el denominador, en $[1,n]$](Mapa_de_comprobaciones.md).

## §14 — Física base

**Corrección.** Estas identidades y cotas se usan con sus condiciones físicas o probabilísticas; no se trasladan automáticamente a una red.

$$
\begin{aligned}
E_{\mathrm{borrado}}&\ge k_BT\ln 2 &&\text{(borrado ideal de un bit)},\\
i\hbar\,\partial_t\psi&=\hat H\psi &&\text{(dominio y operador adecuados)},\\
\Delta x\,\Delta p&\ge\hbar/2 &&\text{(par canónico conjugado)},\\
E_{\mathrm{Hopfield}}&=-\tfrac12\sum_{ij}w_{ij}s_is_j+\sum_i\theta_i s_i
&&\text{(pesos simétricos; diagonal cero)},\\
P_i&=e^{-\beta E_i}/Z,\qquad Z=\sum_j e^{-\beta E_j}
&&\text{(}0<Z<\infty\text{)},\\
(i\hbar\gamma^\mu\partial_\mu-mc)\psi&=0 &&\text{(firma y unidades compatibles)},\\
P(A\mid B)&=P(B\mid A)P(A)/P(B) &&\text{(}P(A),P(B)>0\text{ para definir ambos condicionales)},\\
H_2(p)&=-\sum_i p_i\log_2 p_i &&\text{(}p\text{ normalizada, }0\log_2 0=0\text{)}.
\end{aligned}
$$

[Lean: §14: identidad algebraica de Bayes](Composicion_Lean.md).

## §15 — Umbrales pre-registrados

**Corrección.** Se distinguen dos análisis. **A (contra azar):** el nulo usa la probabilidad base de §1; para 50 Bernoulli i.i.d. al 5 % unilateral, los cortes son 35, 33 y 32 para los tres nulos racionales (y 32 para p=1/2). **B (emparejado):** la comparación usa los aciertos discordantes en las mismas coordenadas. +2 pp y +5 pp equivalen a 1 y 3 aciertos netos; son mínimos de efecto y no cortes de significancia. No se suman al corte A. [Fórmula, cola vacía y extremos de 32/50](Contrastes_y_Componentes.md).

$$
\begin{aligned}
\mathrm{Acc}_{R3.3}(50)&\ge\mathrm{Acc}_{\mathrm{SGHMC}}(50)+0.02,\\
\mathrm{Acc}_{\mathrm{AD}}(50)&\ge\mathrm{Acc}_{\mathrm{Transformer}}(50)+0.05,\\
\mathrm{TPR}_{E}&\ge0.5,\qquad \mathrm{FPR}_{E}\le0.1,\\
\frac{\mathrm{contexto\ efectivo}_{R5.5}}{\mathrm{contexto\ efectivo}_{\mathrm{YaRN}}}&\ge1.5.
\end{aligned}
$$

[Lean: umbrales de aciertos y contraste binomial exacto](Composicion_Lean.md).
