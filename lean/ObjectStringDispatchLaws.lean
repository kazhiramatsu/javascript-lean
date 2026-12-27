import ObjectStringDispatch

/-! Edition boundary and evaluation order. TC39/ecma262#3009,
commit bc1c4451371faf1f219b310c08094b4bd9cbde37, bypasses
GetMethod for every primitive. Both editions check nullish receivers
before any effect on the pattern. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Protocol
open Values (Datum Text)
variable {S : Type} {ops : Ops S} {a : Input} {h t u : Heap S} {e : Value}

theorem rejects (bad : nullish a.receiver = true) (edition : Edition) (ops : Ops S)
    (h : Heap S) : run edition ops a h = some (.typeError,h) := by
  rw [run,bad];rfl

theorem object_agreement (obj : a.pattern = .object i) (ops : Ops S) (h : Heap S) :
    run .es2025 ops a h = run .tc39_3009 ops a h := by
  rw [run,run,obj];rfl

theorem nullish_agreement (bad : nullish a.pattern = true) (ops : Ops S) (h : Heap S) :
    run .es2025 ops a h = run .tc39_3009 ops a h := by
  rw [run,run]
  cases expr : a.pattern with
  | primitive d =>
    rw [expr] at bad
    rw [eligible,bad];rfl
  | symbol _ => rw [expr] at bad;cases bad
  | object _ => rfl

def Primitive (v : Value) := ∀ i, v ≠ .object i

theorem earlier (receiver : nullish a.receiver = false) (p : Primitive a.pattern)
    (defined : nullish a.pattern = false) (ops : Ops S) (h : Heap S) :
    run .es2025 ops a h =
      bind (ops.primitiveGet h a.pattern (key ops a)) (invoke ops a) := by
  rw [run,receiver,eligible,defined]
  dsimp only [Bool.not_false,ite_false,ite_true,preflight,fetch,getV]
  cases expr : a.pattern with
  | object i => exact False.elim (p i expr)
  | _ => rfl

theorem later (receiver : nullish a.receiver = false) (p : Primitive a.pattern)
    (ops : Ops S) (h : Heap S) :
    run .tc39_3009 ops a h = some (.normal none,h) := by
  rw [run,receiver]
  cases expr : a.pattern with
  | object i => exact False.elim (p i expr)
  | _ => rfl

theorem primitive_change (receiver : nullish a.receiver = false) (p : Primitive a.pattern)
    (defined : nullish a.pattern = false)
    (bad : ops.primitiveGet h a.pattern (key ops a) = some (.throwValue e,t)) :
    Executed .es2025 ops a h (.throwValue e,t) ∧
      Executed .tc39_3009 ops a h (.normal none,h) ∧
      run .es2025 ops a h ≠ run .tc39_3009 ops a h := by
  have first : run .es2025 ops a h = some (.throwValue e,t) := by
    rw [earlier receiver p defined,bad];rfl
  have second := later receiver p ops h
  refine ⟨run_iff.mp first,run_iff.mp second,?_⟩
  rw [first,second];intro impossible;cases impossible

theorem flags_first (receiver : nullish a.receiver = false) (obj : a.pattern = .object i)
    (both : a.method.global = true)
    (test : ops.strings.isRegExp h (.object i) = some (.normal true,t)) (edition : Edition) :
    run edition ops a h = bind (ops.strings.conversion.get t i flags) (render ops a) := by
  cases edition <;> rw [run,receiver,preflight,obj] <;> dsimp only <;> rw [both,test] <;> rfl

theorem flags_throw (receiver : nullish a.receiver = false) (obj : a.pattern = .object i)
    (both : a.method.global = true)
    (test : ops.strings.isRegExp h (.object i) = some (.normal true,t))
    (lookup : ops.strings.conversion.get t i flags = some (.throwValue e,u))
    (edition : Edition) : run edition ops a h = some (.throwValue e,u) := by
  rw [flags_first receiver obj both test,lookup];rfl

theorem absent_flags (receiver : nullish a.receiver = false) (obj : a.pattern = .object i)
    (both : a.method.global = true)
    (test : ops.strings.isRegExp h (.object i) = some (.normal true,t))
    (lookup : ops.strings.conversion.get t i flags = some (.normal v,u))
    (empty : nullish v = true) (edition : Edition) :
    run edition ops a h = some (.typeError,u) := by
  rw [flags_first receiver obj both test,lookup]
  change render ops a v u = _
  rw [render,empty];rfl

end JsProof.Objects.Strings.Protocol
