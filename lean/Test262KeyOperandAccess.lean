import Test262KeyOperandSetup

/-! The target is an ordinary record. Evaluate all argument expressions
(including the empty descriptor initializer) before ToPropertyKey.
Only a successful key can start ToPropertyDescriptor or the own lookup. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyOperand
open Objects
open Values (Datum Number)
open Conversion

inductive Argument where
  | decimal (negative : Bool) (c places : Nat)
  | data (v : Datum)
  | ref (x : String)
  deriving Repr, Lean.ToExpr

def operand (h : World) : Argument → Option V
  | .decimal neg c p => do return .primitive (.number (← Decimal.Options.evaluate neg c p))
  | .data v => some (.primitive v)
  | .ref x => (h.extra.data.lookup x).map Objects.Value.object

inductive Method where
  | define | read
  deriving Repr, Lean.ToExpr

structure Request where
  method : Method
  target : String
  arg : Argument
  deriving Repr, Lean.ToExpr

structure Call where
  heap : World
  target : ObjectId
  key : V
  desc : Option ObjectId

def prepare (h : World) (r : Request) : Option Call := do
  let i ← h.extra.data.lookup r.target
  let x ← operand h r.arg
  match r.method with
  | .read => return ⟨h,i,x,none⟩
  | .define =>
    let (j,t) := h.allocate (empty proto)
    return ⟨t,i,x,some j⟩

theorem numeral {h} {r : Request} {neg c p step} (source : r.arg = .decimal neg c p)
    (ok : prepare h r = some step) :
    ∃ n, step.key = .primitive (.number n) ∧ Decimal.Options.Stable neg c p n := by
  unfold prepare at ok
  obtain ⟨i,_,read⟩ := Assign.bind_some_iff.mp ok
  rw [source,operand] at read
  obtain ⟨v,yes,rest⟩ := Assign.bind_some_iff.mp read
  obtain ⟨n,eval,eq⟩ := Assign.bind_some_iff.mp yes
  cases eq
  cases meth : r.method <;> rw [meth] at rest <;> cases rest <;>
    exact ⟨n,rfl,Decimal.Options.stable eval⟩

def hooks : Properties.Hooks State where
  call := noAccessors
  callable := fun h i => ops.callable h (.object i)

def access (i : ObjectId) (k : Key) (h : World) : Option ObjectId → Option (Outcome State V)
  | none => IntrinsicOwn.getOwnDescriptor h i proto k
  | some j => do
    let (.normal f,t) ← Properties.convert hooks j h.nodes.length h {} Properties.order | none
    let o ← t.node i
    let next ← Properties.define o k f
    return (.normal (.object i),t.setNode i next)

inductive Access (i : ObjectId) (k : Key) (h : World) : Option ObjectId → Outcome State V → Prop where
  | read {o} : h.node i = some o →
      Access i k h none (IntrinsicOwn.fromDescriptor h proto (o.own k))
  | define {j f t o next} :
      Properties.Converts hooks j h.nodes.length h {} Properties.order (.normal f,t) →
      t.node i = some o → Properties.Applied o k f next →
      Access i k h (some j) (.normal (.object i),t.setNode i next)

theorem access_iff {i k h d out} : access i k h d = some out ↔ Access i k h d out := by
  constructor
  · cases d with
    | none =>
      intro read
      obtain ⟨o,hit,eq⟩ := Assign.bind_some_iff.mp read
      cases eq
      exact .read hit
    | some j =>
      intro write
      unfold access at write
      obtain ⟨⟨r,t⟩,ran,ok⟩ := Assign.bind_some_iff.mp write
      cases r with
      | typeError | throwValue => cases ok
      | normal f =>
        change (do let o ← t.node i
                   let next ← Properties.define o k f
                   some (Objects.Completion.normal (Objects.Value.object i),t.setNode i next)) = some out at ok
        obtain ⟨o,hit,ok⟩ := Assign.bind_some_iff.mp ok
        obtain ⟨n,valid,eq⟩ := Assign.bind_some_iff.mp ok
        cases eq
        exact .define (Properties.convert_iff.mp ran) hit (Properties.define_iff.mp valid)
  · intro steps
    cases steps with
    | read hit => rw [access,IntrinsicOwn.getOwnDescriptor,hit];rfl
    | @define j f t o next ran hit changed =>
      rw [access,Properties.convert_iff.mpr ran]
      change (do let obj ← t.node i
                 let n ← Properties.define obj k f
                 some (Objects.Completion.normal (Objects.Value.object i),t.setNode i n)) = _
      rw [hit];dsimp only [Bind.bind,Option.bind]
      rw [Properties.define_iff.mpr changed]

def execute (r : Call) : Option (Outcome State V) :=
  (StringKey.run render ops 0 r.heap r.key).bind fun out =>
    out.bind fun key h => access r.target key h r.desc

inductive Executes (r : Call) : Outcome State V → Prop where
  | normal {k s out} : StringKey.Converts render ops 0 r.heap r.key (.normal k,s) →
      Access r.target k s r.desc out → Executes r out
  | fail {s} : StringKey.Converts render ops 0 r.heap r.key (.typeError,s) →
      Executes r (.typeError,s)
  | thrown {e s} : StringKey.Converts render ops 0 r.heap r.key (.throwValue e,s) →
      Executes r (.throwValue e,s)

theorem execute_iff {r out} : execute r = some out ↔ Executes r out := by
  unfold execute
  constructor
  · intro yes
    obtain ⟨⟨a,t⟩,ran,ok⟩ := Assign.bind_some_iff.mp yes
    cases a with
    | normal k => exact .normal (StringKey.run_iff.mp ran) (access_iff.mp ok)
    | typeError => cases ok; exact .fail (StringKey.run_iff.mp ran)
    | throwValue => cases ok; exact .thrown (StringKey.run_iff.mp ran)
  · intro yes
    cases yes with
    | normal step read => rw [StringKey.run_iff.mpr step];exact access_iff.mpr read
    | fail step | thrown step => rw [StringKey.run_iff.mpr step];rfl

theorem failed {r : Call} {s} : execute r = some (.typeError,s) ↔
    Conversion.Exotic.Converts ops 0 r.heap (some .string) r.key (.typeError,s) := by
  rw [execute_iff]
  constructor
  · intro proof
    cases proof with
    | fail fail => exact fail
    | normal _ access =>
      cases r with
      | mk h i k d =>
        cases d with
        | some => cases access
        | none =>
          replace access := access_iff.mpr access
          unfold KeyOperand.access IntrinsicOwn.getOwnDescriptor at access
          obtain ⟨o,_,bad⟩ := Assign.bind_some_iff.mp access
          generalize o.own _ = result at bad
          cases result <;> cases bad
  · exact Executes.fail

end JsProof.Test262.KeyOperand
