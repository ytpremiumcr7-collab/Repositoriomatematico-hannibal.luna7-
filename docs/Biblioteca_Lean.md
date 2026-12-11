# Biblioteca Lean de comprobaciones matemáticas

Lean 4.36.0 y Mathlib v4.36.0. Los módulos contienen únicamente las afirmaciones formalizadas y verificadas; el documento original de hipótesis permanece separado.

| Módulo | Contenido | Evidencia |
| --- | --- | --- |
| [MathAudit.R64C](../MathAudit/R64C.lean) | Entropía de softmax, invariancia, cotas y gradiente euclidiano | [Informe R6.4-C](R64C.md) |
| [MathAudit.R64B](../MathAudit/R64B.lean) | Temperatura adaptativa, atención y convergencia B1/B2 | [Informe R6.4-B](R64B.md) |
| [MathAudit.UniformToroidal](../MathAudit/UniformToroidal.lean) | §1: conteo y probabilidad uniforme en el toro discreto | [Informe y ecuación §1](UniformToroidal.md) |
| [MathAudit.R64BQuantitative](../MathAudit/R64BQuantitative.lean) | B2: derivada exacta, criterio explícito y convergencia sin contracción | [Ecuaciones y verificación](R64B_Cuantitativo.md) |

Desde la raíz del repositorio, con Elan instalado:

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true tests/R64C.lean
lake env lean -DwarningAsError=true tests/R64B.lean
lake env lean -DwarningAsError=true tests/UniformToroidal.lean
lake env lean -DwarningAsError=true tests/R64BQuantitative.lean
```

Para importar toda la biblioteca, usa `import MathAudit`. Para usar un módulo, importa `MathAudit.R64C`, `MathAudit.R64B`, `MathAudit.UniformToroidal` o `MathAudit.R64BQuantitative`. Los enunciados de R6.4-C conservan el espacio de nombres `AuditoriaUsuario`.

Cada comprobación nueva puede agregarse como un módulo independiente bajo `MathAudit/`, con un informe en `docs/` y su importación en `MathAudit.lean`. No se incluyen archivos de checksum ni productos de compilación.
