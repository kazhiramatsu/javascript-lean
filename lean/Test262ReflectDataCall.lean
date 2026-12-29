import Test262ReflectDataScope

/-! Arguments are evaluated before the Reflect call. Only primitive
property keys and symbol identities cross the boundary. No implicit
object conversion or receiver of an unmodelled exotic type can fall
back to the ordinary path. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectData
open Objects
open Objects.Reflection (Method)
open DescriptorScripts (Store State V)
abbrev Reply := Outcome State V

def ordinary (h : Store) (i : ObjectId) :=
  DescriptorScripts.ordinary h i && (h.node i).isSome

def represented (h : Store) : V → Bool
  | .object i => ordinary h i
  | _ => true

def permitted (h : Store) (i : ObjectId) (a : Reflection.Action) :=
  ordinary h i && match a with
  | .read k (.object r) => ReflectAbrupt.safeKey k && ordinary h r
  | .write k _ r => ReflectAbrupt.safeKey k && represented h r
  | .erase k | .has k | .own k => ReflectAbrupt.safeKey k
  | .extensible | .prevent => true
  | _ => false

def dispatch (h : Store) (i : ObjectId) (a : Reflection.Action) : Option Reply := do
  guard (permitted h i a)
  Reflection.ordinary DescriptorScripts.root DescriptorScripts.invoke h i a

theorem performed_iff {h : Store} {i : ObjectId} {a : Reflection.Action} {out : Reply} :
    dispatch h i a = some out ↔ permitted h i a = true ∧
      Reflection.Performed DescriptorScripts.root DescriptorScripts.invoke h i a out :=
  DescriptorScripts.guard_then.trans (and_congr Iff.rfl Reflection.performed_iff)

def ops : Reflection.Ops State :=
  { conversion := ⟨fun _ _ _ => none,fun _ _ => false,fun _ _ _ _ => none⟩
    toPrimitive := 0
    render := DescriptorScripts.primitiveText
    attributes := DescriptorScripts.hooks
    dispatch }

def evaluate : Store → List DataTerm → Option (List V × Store)
  | h,[] => some ([],h)
  | h,x::xs => do
    let (v,s) ← DescriptorScripts.checkValue h x
    let (vs,t) ← evaluate s xs
    return (v::vs,t)

inductive Evaluated : Store → List DataTerm → List V → Store → Prop where
  | done : Evaluated h [] [] h
  | next : DescriptorScripts.checkValue h x = some (v,s) →
      Evaluated s xs vs t → Evaluated h (x::xs) (v::vs) t

theorem evaluated_iff {h t : Store} {xs : List DataTerm} {vs : List V} :
    evaluate h xs = some (vs,t) ↔ Evaluated h xs vs t := by
  induction xs generalizing h vs with
  | nil =>
    constructor
    · intro ok;cases ok;exact .done
    · intro ok;cases ok;rfl
  | cons x xs ih =>
    constructor
    · intro ok
      obtain ⟨⟨v,s⟩,first,next⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨rest,u⟩,more,eq⟩ := Assign.bind_some_iff.mp next
      cases eq
      exact .next first (ih.mp more)
    · intro ok
      cases ok with
      | next first rest =>
        exact Assign.bind_some_iff.mpr ⟨_,first,Assign.bind_some_iff.mpr ⟨_,ih.mpr rest,rfl⟩⟩

def invoke (h : Store) (m : Method) (args : List DataTerm) : Option (V × Store) := do
  let (v::vs,s) ← evaluate h args | none
  let (.normal value,t) ← Reflection.run ops s m v vs | none
  guard (!t.extra.invalid)
  return (value,t)

def Invoked (h : Store) (m : Method) (args : List DataTerm) (answer : V × Store) : Prop :=
  ∃ v vs s, Evaluated h args (v::vs) s ∧
    Reflection.Executes ops s m v vs (.normal answer.1,answer.2) ∧
    answer.2.extra.invalid = false

theorem invoke_iff {h : Store} {m : Method} {args : List DataTerm} {answer : V × Store} :
    invoke h m args = some answer ↔ Invoked h m args answer := by
  constructor
  · intro ok
    obtain ⟨⟨inputs,s⟩,values,rest⟩ := Assign.bind_some_iff.mp ok
    cases inputs with
    | nil => cases rest
    | cons v vs =>
      obtain ⟨⟨tag,t⟩,run,result⟩ := Assign.bind_some_iff.mp rest
      cases tag with
      | normal value =>
        obtain ⟨clean,eq⟩ := DescriptorScripts.guard_then.mp result
        cases eq
        exact ⟨v,vs,s,evaluated_iff.mp values,Reflection.run_iff.mp run,
          (Bool.not_eq_true' _).mp clean⟩
      | _ => cases result
  · rintro ⟨v,vs,s,values,run,clean⟩
    exact Assign.bind_some_iff.mpr ⟨_,evaluated_iff.mpr values,Assign.bind_some_iff.mpr
      ⟨_,Reflection.run_iff.mpr run,DescriptorScripts.guard_then.mpr
        ⟨(Bool.not_eq_true' _).mpr clean,rfl⟩⟩⟩

end JsProof.Test262.ReflectData
