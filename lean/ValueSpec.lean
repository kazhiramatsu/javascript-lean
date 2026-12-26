import ValueModel

/- Independent total contracts. Tests inspect the input, never an execution
   result or a trace. A missing projection denotes undefined in the contract.
   The implementation must establish that it can return this result safely. -/
set_option backward.match.sparseCases false

namespace JsProof.Values

inductive SortName where
  | primitive | bigint | boolean | number | string
  deriving Repr, Lean.ToExpr, DecidableEq

structure Domain where
  base : SortName
  nullable : Bool := false
  deriving Repr, Lean.ToExpr

def Domain.includes (d : Domain) : Datum → Bool
  | .null | .undef => d.nullable || decide (d.base = .primitive)
  | .big _ => decide (d.base = .bigint) || decide (d.base = .primitive)
  | .flag _ => decide (d.base = .boolean) || decide (d.base = .primitive)
  | .number _ => decide (d.base = .number) || decide (d.base = .primitive)
  | .text _ => decide (d.base = .string) || decide (d.base = .primitive)

def Domain.accepts (d : Domain) : Shape → Bool
  | .null | .undef => d.nullable || decide (d.base = .primitive)
  | .big _ => decide (d.base = .bigint) || decide (d.base = .primitive)
  | .flag _ => decide (d.base = .boolean) || decide (d.base = .primitive)
  | .text _ => decide (d.base = .string) || decide (d.base = .primitive)
  | _ => decide (d.base = .number) || decide (d.base = .primitive)

theorem Domain.exact (d : Domain) (x : Datum) : d.includes x = d.accepts x.shape := by
  cases x with
  | number n =>
    simp only [Datum.shape, Number.shape]
    split <;> first | rfl | split <;> rfl
  | _ => rfl

inductive Guard where
  | const (b : Bool)
  | truth
  | test (t : Test)
  | has (i : Fin 8)
  | neg (g : Guard)
  | both (a b : Guard)
  | either (a b : Guard)
  deriving Repr, Lean.ToExpr

def Guard.holds (x : Datum) : Guard → Bool
  | .const b => b
  | .truth => x.truth
  | .test t => x.test t
  | .has i => match x with
    | .text s => decide (i.val < s.length)
    | _ => false
  | .neg g => !g.holds x
  | .both a b => a.holds x && b.holds x
  | .either a b => a.holds x || b.holds x

def Guard.onShape (s : Shape) : Guard → Bool
  | .const b => b
  | .truth => s.truth
  | .test t => s.test t
  | .has i => match s with
    | .text n => decide (i.val < n)
    | _ => false
  | .neg g => !g.onShape s
  | .both a b => a.onShape s && b.onShape s
  | .either a b => a.onShape s || b.onShape s

theorem Guard.exact (g : Guard) (x : Datum) : g.holds x = g.onShape x.shape := by
  induction g with
  | const => rfl
  | truth => exact shape_truth x
  | test t => exact shape_test x t
  | has i =>
    cases x with
    | text s => exact width_test i.isLt s.length
    | number n =>
      simp only [Datum.shape, Number.shape]
      split <;> first | rfl | split <;> rfl
    | _ => rfl
  | neg a ha => rw [holds, onShape, ha]
  | both a b ha hb | either a b ha hb => rw [holds, onShape, ha, hb]

inductive Expect where
  | arg
  | lit (v : Datum)
  | length
  | unit (i : Fin 8)
  | predicate (g : Guard)
  | typeError
  | choose (g : Guard) (a b : Expect)
  deriving Repr, Lean.ToExpr

def Expect.result (x : Datum) : Expect → Output Datum
  | .arg => x.out
  | .lit v => v.out
  | .length => (Projection.apply x .length).out
  | .unit i => (Projection.apply x (.unit i.val)).out
  | .predicate g => (Datum.flag (g.holds x)).out
  | .typeError => .typeError
  | .choose g a b => if g.holds x then a.result x else b.result x

def Expect.predict (s : Shape) : Expect → Output Projection
  | .arg => .ret .arg s.truth s.nullish
  | .lit v => fixed v
  | .length => match s with
    | .text n => .ret .length (decide (0 < n)) false
    | _ => fixed .undef
  | .unit i => match s with
    | .text n => if i.val < n then .ret (.unit i.val) true false else fixed .undef
    | _ => fixed .undef
  | .predicate g => fixed (.flag (g.onShape s))
  | .typeError => .typeError
  | .choose g a b => if g.onShape s then a.predict s else b.predict s

theorem Expect.isolated (post : Expect) (x : Datum) : (post.result x).isolated = true := by
  induction post with
  | choose g a b ha hb =>
    rw [result]
    cases g.holds x
    · exact hb
    · exact ha
  | _ => rfl

theorem Expect.exact (post : Expect) (x : Datum) :
    post.result x = (post.predict x.shape).map (Projection.apply x) := by
  induction post with
  | arg => exact read_exact x .input rfl
  | lit => rfl
  | length =>
    cases x with
    | text s => exact read_exact (.text s) (.length false) rfl
    | number n =>
      simp only [Datum.shape, Number.shape]
      split <;> first | rfl | split <;> rfl
    | _ => rfl
  | unit i =>
    cases x with
    | text s =>
      simp only [result, Datum.shape, predict]
      cases Nat.lt_or_ge i.val s.length with
      | inl h =>
        rw [ite_eq_left ((width_lt i.isLt _).mpr h), Output.map, Projection.apply,
          Text.atUnit_get h]
        rfl
      | inr h =>
        have miss : ¬i.val < width s.length :=
          fun hi => Nat.not_lt_of_ge h ((width_lt i.isLt _).mp hi)
        rw [ite_eq_right miss, Projection.apply, Text.atUnit_none.mpr h]
        rfl
    | number n =>
      simp only [Datum.shape, Number.shape]
      split <;> first | rfl | split <;> rfl
    | _ => rfl
  | predicate g =>
    rw [result, g.exact]
    rfl
  | typeError => rfl
  | choose g a b ha hb =>
    rw [result, predict, g.exact]
    cases g.onShape x.shape
    · exact hb
    · exact ha

structure Function extends Decl where
  domain : Domain
  pre : Guard
  post : Expect
  deriving Repr, Lean.ToExpr

abbrev Program := List Function

def Admits (f : Function) (x : Datum) : Prop :=
  x.WellFormed ∧ f.domain.includes x = true ∧ f.pre.holds x = true

def Function.allows (f : Function) (s : Shape) : Bool :=
  f.domain.accepts s && f.pre.onShape s

theorem admits_iff (f : Function) (x : Datum) :
    Admits f x ↔ x.WellFormed ∧ f.allows x.shape = true := by
  rw [Admits, Function.allows, Bool.and_eq_true, f.domain.exact, f.pre.exact]

def Valid (f : Function) : Prop :=
  (∃ x, Admits f x) ∧ ∀ x, Admits f x → Exec (concrete x) f.body (f.post.result x)

def Pure (f : Function) : Prop :=
  ∀ x, Admits f x → ∀ o, Exec (concrete x) f.body o → o.isolated = true

def Uniform (f : Function) : Prop :=
  ∀ x, Admits f x → ∃ o, Exec (concrete x) f.body o ∧
    ∀ extra, drive (concrete x) (f.body.bound + extra) (.visit f.body []) = some o

theorem uniform (f : Function) : Uniform f :=
  fun x _ => ⟨_, exec_iff.mpr rfl, terminates (concrete x) f.body⟩

theorem valid_pure {f : Function} (h : Valid f) : Pure f := by
  intro x hx o run
  have eq := (exec_iff.mp run).symm.trans (exec_iff.mp (h.2 x hx))
  rw [eq]
  exact f.post.isolated x

end JsProof.Values
