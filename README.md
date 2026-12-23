# Teorema #205 de MILO — Semiperíodo Exacto $8$ y Orden Multiplicativo $16$ de $h_{5,191}$ en $(\mathbb{Z}/191\mathbb{Z})[i]$ (`period191`)

**Proyecto:** MILO — Cuadrados Mágicos de Cuadrados $3 \times 3$ (Nivel Triprimo $N_3$, Código `#1`)  
**Autor:** Guillermo Antonio Rojas Avilés — Honda, Tolima, Colombia ([https://cuadradosmagicos3x3.com/](https://cuadradosmagicos3x3.com/))  
**Identificador Lean 4:** `MILO.CierreFamilia_5a_17_661.Bloque1.period191`  
**Fuente en el proyecto:** `FORMAL_N3/Codigo01_MILO661_Bloque1_Mod7_Normas_Barrera.lean` (línea 93)  
**Verificación formal:** Lean `4.36.0` + Mathlib (`0 sorry`, `0 sorryAx`, sin `native_decide`, únicamente axiomas estándar `[propext, Quot.sound]` en `period191` y `[propext, Classical.choice, Quot.sound]` en las extensiones) + SymPy `1.14.0` (`ALL_OK`).

---

## Español

### Enunciado del Teorema #205

En el anillo gaussiano $(\mathbb{Z}/191\mathbb{Z})[i]$, la fase normalizada $h_{5,191} = (15, 106)$ asociada a $(1 + 2i)^4 / 25$ satisface:

$$\mathrm{gp}(h_{5,191}, 8) = (-1, 0) \qquad \text{y} \qquad \mathrm{gp}(h_{5,191}, 16) = (1, 0).$$

### Motores estructurales certificados en este paquete

1. **Motor 1 (`normalizacion_y_norma_unitaria_h5_191`):** Certifica $25 \cdot h_{5,191} = (1 + 2i)^4 \pmod{191}$, norma unitaria $15^2 + 106^2 \equiv 1 \pmod{191}$ e inverso por conjugación.
2. **Motor 2 (`orden_exacto_16_y_semiperiodo_8_h5_191`):** Demuestra que $16$ es el orden multiplicativo exacto y $8$ el semiperíodo mínimo, con $h_{5,191}^4 = (0, -1) = -i$.
3. **Motor 3 (`reduccion_universal_mod16_y_mod8_con_signo`):** Reduce **todo exponente $a \in \mathbb{N}$** de la familia $L = 5^a \cdot 17 \cdot 661$ a $a \bmod 16$ y a $8$ clases con signo ($a \bmod 8$), con inversión exacta $h_{5,191}^{a+8} = -h_{5,191}^a$.
4. **Motor 4 (`preservacion_norma_unitaria_toda_potencia_191`):** Demuestra por inducción que $N(h_{5,191}^a) = 1$ para todo $a \in \mathbb{N}$.
5. **Motor 5 (`necesidad_y_contraste_semiperiodo_205`):** Contrasta con $h_{5,7} = (0, 1)$ módulo $7$ (semiperíodo $2$, orden $4$) y certifica la distinción por pares de las $8$ clases con signo.

### Delimitación honesta del alcance

El Teorema `#205` certifica incondicionalmente el orden $16$ y semiperíodo $8$ de $h_{5,191}$ en $(\mathbb{Z}/191\mathbb{Z})[i]$, colapsando todo exponente $a \in \mathbb{N}$ de $L = 5^a \cdot 17 \cdot 661$ a ocho clases finitas con signo. No cierra por sí solo la totalidad de $N_3$ ni resuelve el problema global $9/9$ para centros con $\omega(E) \ge 4$.

---

## English

### Statement of Theorem #205

In the Gaussian ring $(\mathbb{Z}/191\mathbb{Z})[i]$, the normalized phase $h_{5,191} = (15, 106)$ associated with $(1 + 2i)^4 / 25$ satisfies $h_{5,191}^8 = (-1, 0)$ and $h_{5,191}^{16} = (1, 0)$.

### Highlights and Certified Structural Engines

- **Exact order 16 & unit norm:** Certifies $25 h_{5,191} = (1+2i)^4$, $N(h_{5,191}) = 1$, $h_{5,191}^4 = (0, -1)$, exact order $16$, and exact minimal semiperiod $8$.
- **Universal exponent collapse:** Reduces every exponent $a \in \mathbb{N}$ of the infinite family $L = 5^a \cdot 17 \cdot 661$ to 8 signed classes modulo $191$ and proves $N(h_{5,191}^a) = 1$ for all $a \in \mathbb{N}$.
- **Honest scope:** Provides the modular exponent-collapse engine for Code `#1`; does not by itself close all of $N_3$ or $9/9$ for $\omega(E) \ge 4$.

---

## Contenido del paquete (12 archivos canónicos)

1. `Articulo_Cientifico_Teorema_205.pdf` / `Articulo_Cientifico_Teorema_205.tex`
2. `Demostracion_Completa_Teorema_205.pdf` / `Demostracion_Completa_Teorema_205.tex`
3. `README.md`
4. `Teorema205Period191.lean` (extracto fiel y autocontenido del Teorema `#205`)
5. `Teorema205Period191Verificado.lean` (Motores 1–5 + `teorema_205_maestro` + `#print axioms`)
6. `VERIFICACION_FINAL_LEAN.txt`
7. `verificacion_lean_registro.txt`
8. `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`
