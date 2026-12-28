import Test262StatementPairEvalRealm

/-!
Assertions compare only undefined, nonnegative integers and object references. Structural equality coincides with SameValue for these data. Readback can invoke only the returned arrow, which must leave the heap unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StatementPairEval
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Object ObjectId Descriptor)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open ArrowBindings (Store Closure)
open AnnexProperty (allowed permit)
open Objects.TopLevel (Env)
open StatementPair (Frame Place Ran)
open ArrowBindings (property)
open EvalResult (Site Engine perform)

def propertyRead (s : Frame) (name : String) := VariableGlobal.value s.env.target (.name name)

def invoke (s : Frame) (receiver : V) : Option V := do
  let c ← s.closure
  guard (receiver = .object c.pointer)
  let (v,t) ← c.invoke s.heap .undef []
  guard (t.nodes = s.heap.nodes)
  pure v

theorem invoked {s x v} (ok : invoke s x = some v) :
    ∃ c : Closure, s.closure = some c ∧ x = .object c.pointer ∧
      ArrowBindings.Called c s.heap [] v s.heap := by
  obtain ⟨c,h,r⟩ := unpack ok
  obtain ⟨_,a,r⟩ := unpack r
  obtain ⟨⟨v,t⟩,b,r⟩ := unpack r
  obtain ⟨_,g,m⟩ := unpack r
  cases m
  have same : t = s.heap := by
    have cells := allowed g
    cases t
    cases ready : s.heap
    rw [ready] at cells
    cases cells
    rfl
  subst t
  exact ⟨c,h,allowed a,ArrowBindings.called_iff.mp b⟩

def readPrototype (s : Frame) : Option V := do
  let obj ← propertyRead s "Object"
  guard (property s.heap obj (key "getPrototypeOf") = some (.object 5))
  let .object i ← propertyRead s "result" | none
  let o ← s.heap.node i
  pure (Objects.Prototypes.encode o.prototype)

theorem prototype_read {s v} (ok : readPrototype s = some v) :
    ∃ obj i o, propertyRead s "Object" = some obj ∧
      property s.heap obj (key "getPrototypeOf") = some (.object 5) ∧
      propertyRead s "result" = some (.object i) ∧ s.heap.node i = some o ∧
      v = Objects.Prototypes.encode o.prototype := by
  obtain ⟨obj,h,r⟩ := unpack ok
  obtain ⟨_,k,r⟩ := unpack r
  obtain ⟨x,y,r⟩ := unpack r
  cases x with
  | object i =>
    obtain ⟨o,l,z⟩ := unpack r
    cases z
    exact ⟨obj,i,o,h,allowed k,y,l,rfl⟩
  | _ => cases r

def Left.value (s : Frame) : Left → Option V
  | .result => propertyRead s "result"
  | .invoke => do StatementPairEval.invoke s (← propertyRead s "result")
  | .proto => readPrototype s
  | .length => do property s.heap (← propertyRead s "result") Objects.Assign.lengthKey
  | .item n => do property s.heap (← propertyRead s "result") (Objects.Assign.indexKey n)

def Right.value (s : Frame) : Right → Option V
  | .number n => some (num n)
  | .undef => propertyRead s "undefined"
  | .expected => propertyRead s "expected"
  | .arrayProto => do property s.heap (← propertyRead s "Array") (key "prototype")

def Probe.compare (s : Frame) (p : Probe) : Option V := do
  let a ← p.lhs.value s
  let b ← p.rhs.value s
  guard (a = b)
  pure a

theorem compared {s p v} : Probe.compare s p = some v ↔
    p.lhs.value s = some v ∧ p.rhs.value s = some v := by
  constructor
  · intro ok
    obtain ⟨a,x,r⟩ := unpack ok
    obtain ⟨b,y,r⟩ := unpack r
    obtain ⟨_,yes,result⟩ := unpack r
    cases result
    cases allowed yes
    exact ⟨x,y⟩
  · rintro ⟨x,y⟩
    exact repack x (repack y (repack (permit rfl) rfl))

abbrev Log := List (V × Option Text)

def confirm (s : Frame) : List Probe → Option Log
  | [] => some []
  | p :: ps => do
    let v ← p.compare s
    pure ((v,p.message) :: (← confirm s ps))

inductive Checked (s : Frame) : List Probe → Log → Prop
  | endOfList : Checked s [] []
  | next {p : Probe} : p.lhs.value s = some a → p.rhs.value s = some a →
      Checked s ps vs → Checked s (p::ps) ((a,p.message)::vs)

theorem confirm_iff {s ps vs} : confirm s ps = some vs ↔ Checked s ps vs := by
  constructor
  · induction ps generalizing vs with
    | nil => intro ok; cases ok; exact .endOfList
    | cons p ps ih =>
      intro ok
      obtain ⟨_,hit,r⟩ := unpack ok
      obtain ⟨_,done,r⟩ := unpack r
      cases r
      exact .next (compared.mp hit).1 (compared.mp hit).2 (ih done)
  · intro h
    induction h with
    | endOfList => rfl
    | next x y _ ih => exact repack (compared.mpr ⟨x,y⟩) (repack ih rfl)

theorem Checked.count {s ps vs} (checks : Checked s ps vs) : vs.length = ps.length := by
  induction checks with
  | endOfList => rfl
  | next _ _ _ ih => exact congrArg Nat.succ ih

end JsProof.Test262.StatementPairEval
