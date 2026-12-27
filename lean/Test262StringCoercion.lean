import Test262StringState
import ObjectToDescriptor

/-! ECMA-262 (2025) §§7.1.1 and 7.2.6. Method lookup is ordinary
[[Get]] on the original receiver. The source fragment supplies only
own data methods and the indicated intrinsic prototypes. Its only
permitted accessor, used by search profiles, throws a Test262Error. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringScripts
open Objects
open Values (Datum Text Number)

def raiseError (h : World) : Outcome State Objects.Value :=
  let (e,t) := fresh h (proto 6)
  (.throwValue e,t)

def getter : Calls State := fun _ _ _ h => raiseError h

def lookup (h : World) (i : ObjectId) (k : Key) :=
  Objects.get getter h i k (.object i) 3

theorem lookup_iff :
    lookup h i k = some out ↔ Get getter h i k (.object i) 3 out := get_iff.symm

def bump : Option String → World → Option World
  | none,h => some h
  | some name,h => do
    let b ← h.extra.binding name
    guard (b.counter ∧ h.extra.count name < 9007199254740991)
    return {h with extra.ticks := name :: h.extra.ticks}

def invoke (body : Body) (h : World) : Option (Outcome State Objects.Value) := do
  let t ← bump body.tick h
  match body.exit with
  | .give x => do
    let (v,u) ← simple x t
    return (.normal v,u)
  | .raise => return raiseError t

theorem incremented (hit : bump (some name) h = some t) :
    t.extra.ticks = name :: h.extra.ticks ∧ t.nodes = h.nodes := by
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨_,_,finish⟩ := Assign.bind_some_iff.mp rest
  cases finish
  exact ⟨rfl,rfl⟩

theorem abrupt_keeps_ticks (hit : invoke ⟨some name,.raise⟩ h = some (c,t)) :
    t.extra.ticks = name :: h.extra.ticks ∧ c = .throwValue (.object h.nodes.length) := by
  obtain ⟨u,inc,finish⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨ticks,nodes⟩ := incremented inc
  cases finish
  exact ⟨ticks,congrArg (fun xs : List Object => Completion.throwValue (.object xs.length)) nodes⟩

def user (h : World) (j : ObjectId) : Option Body :=
  (h.extra.bodies.find? (fun p => p.1 == j)).map Prod.snd

def callable (h : World) : Objects.Value → Bool
  | .object i => [2,3,4,8,9,11,12,14,15,17,18,20,21,22].contains i || (user h i).isSome
  | _ => false

def unbox (h : World) (j i : ObjectId) : Option Objects.Value := do
  let (_,v) ← h.extra.wrappers.find? (fun p => p.1 == i)
  let protoId ← wrapperPrototype v
  if j = protoId+1 ∨ (j = 22 ∧ protoId = 19) then return v
  guard (j = protoId+2)
  let .primitive d := v | none
  return .primitive (.text (← codec.render d))

def call (h : World) (fn recv : Objects.Value) (_args : List Objects.Value) :
    Option (Outcome State Objects.Value) := do
  let .object j := fn | none
  let .object i := recv | none
  if let some b := user h j then return ← invoke b h
  match j with
  | 2 => return (.normal recv,h)
  | 3 => return (.normal (.primitive (.text (Assignments.ascii "[object Object]"))),h)
  | 4 =>
    let (_,entry) ← h.extra.arrays.find? (fun p => p.1 == i)
    return (.normal (.primitive (.text (← BigIntWidth.joined entry))),h)
  | _ => return (.normal (← unbox h j i),h)

def conversion : Conversion.Operations State := ⟨lookup,callable,call⟩

theorem user_call (hit : user h j = some b) (args : List Objects.Value) :
    call h (.object j) (.object i) args = invoke b h := by
  simp only [call,hit]

def isRegExp (branded : World → ObjectId → Bool) (h : World) :
    Objects.Value → Option (Outcome State Bool)
  | .object i => do
    let read ← lookup h i matchKey
    read.bind fun v t =>
      let result := if v = .undef then branded t i else Objects.Properties.truthy v
      some (.normal result,t)
  | _ => some (.normal false,h)

theorem match_throws (branded : World → ObjectId → Bool)
    (bad : Get getter h i matchKey (.object i) 3 (.throwValue e,t)) :
    isRegExp branded h (.object i) = some (.throwValue e,t) := by
  rw [isRegExp,lookup_iff.mpr bad];rfl

theorem match_present (branded : World → ObjectId → Bool)
    (ok : Get getter h i matchKey (.object i) 3 (.normal v,t)) (actual : v ≠ .undef) :
    isRegExp branded h (.object i) = some (.normal (Objects.Properties.truthy v),t) := by
  rw [isRegExp,lookup_iff.mpr ok]
  dsimp only [Bind.bind,Option.bind,Outcome.bind]
  rw [ite_eq_right actual]

def operations : Strings.Ops State :=
  ⟨codec,conversion,Symbols.Constant.toPrimitive.id,isRegExp (fun _ _ => false)⟩

end JsProof.Test262.StringScripts
