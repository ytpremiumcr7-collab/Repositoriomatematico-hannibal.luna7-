# Biblioteca Lean de comprobaciones matemáticas

Lean 4.36.0 y Mathlib v4.36.0. Los módulos contienen únicamente las afirmaciones formalizadas y verificadas; el documento original de hipótesis permanece separado.

| Módulo | Contenido | Evidencia |
| --- | --- | --- |
| [MathAudit.R64C](../MathAudit/R64C.lean) | Entropía de softmax, invariancia, cotas y gradiente euclidiano | [Informe R6.4-C](R64C.md) |
| [MathAudit.R64B](../MathAudit/R64B.lean) | Temperatura adaptativa, atención y convergencia B1/B2 | [Informe R6.4-B](R64B.md) |
| [MathAudit.UniformToroidal](../MathAudit/UniformToroidal.lean) | §1: conteo y probabilidad uniforme en el toro discreto | [Informe y ecuación §1](UniformToroidal.md) |
| [MathAudit.R64BQuantitative](../MathAudit/R64BQuantitative.lean) | B2: derivada exacta, criterio explícito y convergencia sin contracción | [Ecuaciones y verificación](R64B_Cuantitativo.md) |
| [MathAudit.R64CStationary](../MathAudit/R64CStationary.lean) | R6.4-C: caracterización puntual del gradiente y monotonía en temperatura | [Ecuaciones y verificación](R64C_Estacionariedad.md) |
| [MathAudit.UniformToroidalReal](../MathAudit/UniformToroidalReal.lean) | §1: radio real, probabilidad exacta y umbral de saturación | [Ecuación con piso](UniformToroidalReal.md) |
| [MathAudit.AttentionInvariants](../MathAudit/AttentionInvariants.lean) | §6, §9 y §13: reindexación, cancelación y centrado de softmax | [Piezas y cobertura](Mapa_de_comprobaciones.md) |
| [MathAudit.ResidualGeometry](../MathAudit/ResidualGeometry.lean) | §3: mínimos cuadrados, ortogonalidad y distancia circular | [Ecuaciones y contraejemplos](R33_Residual.md) |
| [MathAudit.FiniteChecks](../MathAudit/FiniteChecks.lean) | §4, §5 y §15: recurrencias, momentos y cortes exactos | [Bloques y pruebas de composición](Composicion_Lean.md) |
| [MathAudit.KernelComposition](../MathAudit/KernelComposition.lean) | §8 y §10: Gram, balance detallado y mezclas | [Bloques y pruebas de composición](Composicion_Lean.md) |
| [MathAudit.AlgebraicChecks](../MathAudit/AlgebraicChecks.lean) | §7, §12 y §14: Clifford, conjugación y Bayes | [Bloques y pruebas de composición](Composicion_Lean.md) |
| [MathAudit.GibbsInterface](../MathAudit/GibbsInterface.lean) | ▲AI: Gibbs finito y núcleo Metropolis–Hastings reversible | [Interfaz y plaqueta Ising](Interfaces_AI_R64A.md) |
| [MathAudit.AttentionInterface](../MathAudit/AttentionInterface.lean) | §11-A: máscaras, cancelación y acople de centrado con balance | [Interfaz de atención](Interfaces_AI_R64A.md) |
| [MathAudit.MeanFieldEntropy](../MathAudit/MeanFieldEntropy.lean) | ▲AI: entropía binaria de magnetización, estacionariedad y regla de la cadena | [Campo medio y atención por par](Campo_Medio_y_Entropia_por_Par.md) |
| [MathAudit.PairEntropyAttention](../MathAudit/PairEntropyAttention.lean) | §11-A: no cancelación exacta y efecto sobre razones de probabilidades | [Campo medio y atención por par](Campo_Medio_y_Entropia_por_Par.md) |
| [MathAudit.LegoComposition](../MathAudit/LegoComposition.lean) | §11-A: reindexación general e iff matricial; cota local para MH con sesgos opuestos | [Medición Ising ▲AI](Ising_MH_Campo_Medio.md) |
| [MathAudit.StrictAttention](../MathAudit/StrictAttention.lean) | §11-A: soporte estricto, salida nula y criterio exacto de cambio de salida | [Máscara y grupos](Mascara_Estricta_y_Grupos.md) |
| [MathAudit.InvolutiveProposal](../MathAudit/InvolutiveProposal.lean) | ▲AI: propuestas simétricas como mezclas de involuciones, composición con Gibbs-MH | [Máscara y grupos](Mascara_Estricta_y_Grupos.md) |
| [MathAudit.StressInterfaces](../MathAudit/StressInterfaces.lean) | Máscara reindexada, salidas detectables por coordenadas y cancelación de frontera | [Auditoría de composición](Auditoria_Exhaustiva_Legos.md) |
| [MathAudit.ReversibleTilt](../MathAudit/ReversibleTilt.lean) | MH: reutilizar una propuesta reversible bajo un objetivo inclinado | [Interfaces más fuertes](Interfaces_Mas_Fuertes.md) |
| [MathAudit.AttentionReadoutCovariance](../MathAudit/AttentionReadoutCovariance.lean) | §11-A: respuesta exacta por covarianza y lectura estrictamente decreciente | [Interfaces más fuertes](Interfaces_Mas_Fuertes.md) |
| [MathAudit.NegativeTemperatureCoefficient](../MathAudit/NegativeTemperatureCoefficient.lean) | §11-B2: existencia, unicidad para coeficiente no positivo y cota residual | [Interfaces más fuertes](Interfaces_Mas_Fuertes.md) |
| [MathAudit.MonochromaticProposal](../MathAudit/MonochromaticProposal.lean) | ▲AI: elegibilidad inversa y cociente de conteos para grupos monocromáticos | [Grupos y PCA](Grupos_Monocromaticos_y_PCA.md) |
| [MathAudit.DirectedBridges](../MathAudit/DirectedBridges.lean) | Gram simétrico no garantiza rapidez; bisección con bracket y ancho certificado | [Tres giros dirigidos](Puentes_Dirigidos.md) |
| [MathAudit.DiscretePushforward](../MathAudit/DiscretePushforward.lean) | §2: masas por fibra, conservación y composición | [Auditoría integral](Auditoria_Integral.md) |
| [MathAudit.MomentAndGame](../MathAudit/MomentAndGame.lean) | §5/§10: momentos con entrada variable y columnas minimizadoras | [Auditoría integral](Auditoria_Integral.md) |
| [MathAudit.CliffordObstruction](../MathAudit/CliffordObstruction.lean) | §7: obstrucción a toda cuarta gamma en la representación dada | [Auditoría integral](Auditoria_Integral.md) |
| [MathAudit.UniformStationary](../MathAudit/UniformStationary.lean) | §8: uniforme estacionario si y solo si simetría efectiva | [Auditoría integral](Auditoria_Integral.md) |
| [MathAudit.RationalBinomial](../MathAudit/RationalBinomial.lean) | §15: umbrales exactos para nulos racionales | [Auditoría integral](Auditoria_Integral.md) |
| [MathAudit.MaskedStationaryComponents](../MathAudit/MaskedStationaryComponents.lean) | §8: clasificación estacionaria con máscara simétrica, por componente | [§15 y §8](Contrastes_y_Componentes.md) |

[Referencia limpia de las 15 ecuaciones](Ecuaciones_Corregidas.md). Las secciones con respaldo en la biblioteca enlazan a sus demostraciones; las demás se conservan como referencia matemática.

Desde la raíz del repositorio, con Elan instalado:

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true tests/R64C.lean
lake env lean -DwarningAsError=true tests/R64B.lean
lake env lean -DwarningAsError=true tests/UniformToroidal.lean
lake env lean -DwarningAsError=true tests/R64BQuantitative.lean
lake env lean -DwarningAsError=true tests/R64CStationary.lean
lake env lean -DwarningAsError=true tests/UniformToroidalReal.lean
lake env lean -DwarningAsError=true tests/AttentionInvariants.lean
lake env lean -DwarningAsError=true tests/ResidualGeometry.lean
lake env lean -DwarningAsError=true tests/Composicion.lean
lake env lean -DwarningAsError=true tests/Interfaces.lean
lake env lean -DwarningAsError=true tests/MeanFieldPair.lean
lake env lean -DwarningAsError=true tests/LegoComposition.lean
lake env lean -DwarningAsError=true tests/StrictAttention.lean
lake env lean -DwarningAsError=true tests/StressInterfaces.lean
lake env lean -DwarningAsError=true tests/StrongerInterfaces.lean
lake env lean -DwarningAsError=true tests/MonochromaticProposal.lean
lake env lean -DwarningAsError=true tests/DirectedBridges.lean
lake env lean -DwarningAsError=true tests/RepositoryStrengthened.lean
lake env lean -DwarningAsError=true tests/MaskedStationaryComponents.lean
```

Para importar toda la biblioteca, usa `import MathAudit`. Para usar un módulo individual, importa su nombre tal como aparece en la tabla. Los enunciados de R6.4-C conservan el espacio de nombres `AuditoriaUsuario`.

Cada comprobación nueva puede agregarse como un módulo independiente bajo `MathAudit/`, con un informe en `docs/` y su importación en `MathAudit.lean`. No se incluyen archivos de checksum ni productos de compilación.

[Definiciones pendientes para componer nuevos bloques](Definiciones_para_componer.md).
