import FlowIntrinsicVerifyExtra

/-!
Both propertyHelper entry points retain the same descriptor semantics
as IntrinsicVerify. The source selection determines whether the holder
is the base or a function reached by another evaluation of the target.
Evaluate a self-reference in the argument object before inspecting the
descriptor. The remaining fields are literals, so their order is immaterial.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicVerifyComposition
open Objects IntrinsicVerify IntrinsicPlans
open IntrinsicOwn (Reads HasSlot)
open GeneratorMeta (V key)
open Flow (Runs)
variable {S : Type} {r : Layout S} {p : IntrinsicVerify.Program} {s : Site}
  {h t u : Heap S} {i : ObjectId} {k : Key} {v x : V}
  {target : Target} {call : Calls S}

def selection : Slot → Selection
  | .direct => .direct
  | .name _ => .name
  | .length _ => .length

theorem selected (ok : Approved p s) : selection s.slot = p.selection := by
  have found := ok.found
  unfold Program.site siteAt at found
  obtain ⟨⟨tag,_⟩,_,next⟩ := GeneratorMeta.unpack found
  cases pick : p.selection with
  | direct => rw [pick] at next; cases next; rfl
  | name | length =>
    rw [pick] at next
    cases tag with
    | function =>
      obtain ⟨_,_,result⟩ := GeneratorMeta.unpack next
      cases result
      rfl
    | _ => cases next

def choose (r : Layout S) (target : Target) : Selection → Code S Unit
  | .direct =>
    seq (bound r target) (seq (ensure (decide (r.holder = r.base)))
      (ensure (decide (r.attr = r.property))))
  | .name =>
    seq (reference r target) (seq (ensure (decide (r.value = .object r.holder)))
      (ensure (decide (r.attr = key "name"))))
  | .length =>
    seq (reference r target) (seq (ensure (decide (r.value = .object r.holder)))
      (ensure (decide (r.attr = key "length"))))

theorem choose_checked (ok : Approved p s) (ready : Prepared r p s) :
    Checks r.heap (choose r p.target p.selection) True := by
  intro t
  rw [← selected ok]
  have loc := ready.choose
  cases hit : s.slot <;> rw [hit] at loc
  · exact Checks.congr (Checks.both (bound_checked r p.target)
      (Checks.both (Checks.test (r.holder = r.base)) (Checks.test (r.attr = r.property))))
      ⟨fun _ => trivial,fun _ => ⟨ready.resolve,loc⟩⟩
  · exact Checks.congr (Checks.both (reference_checked r p.target)
      (Checks.both (Checks.test (r.value = .object r.holder)) (Checks.test (r.attr = key "name"))))
      ⟨fun _ => trivial,fun _ => ⟨ready.read,loc⟩⟩
  · exact Checks.congr (Checks.both (reference_checked r p.target)
      (Checks.both (Checks.test (r.value = .object r.holder)) (Checks.test (r.attr = key "length"))))
      ⟨fun _ => trivial,fun _ => ⟨ready.read,loc⟩⟩

def checkedDescriptor (r : Layout S) (p : IntrinsicVerify.Program) (old : V) : Code S Unit :=
  expect (descriptor r.holder r.attr)
    (.data old p.fields.writable p.fields.enumerable p.fields.configurable)

def fields (r : Layout S) (p : IntrinsicVerify.Program) (old : V) : Expected → Code S Unit
  | .absent => checkedDescriptor r p old
  | .self => seq (reference r p.target) (seq (checkedDescriptor r p old)
      (seq (ensure (decide (r.value = old))) (equal r.holder r.attr old)))
  | .literal x => seq (checkedDescriptor r p old)
      (seq (ensure (decide (x = old))) (equal r.holder r.attr x))

theorem fields_checked (r : Layout S) (p : IntrinsicVerify.Program) (old : V) (e : Expected) :
    Checks r.heap (fields r p old e)
      (HasSlot r.heap r.holder r.attr
        (.data old p.fields.writable p.fields.enumerable p.fields.configurable) ∧
        e.Observes r p.target old) := by
  intro t
  have slot : Checks r.heap (checkedDescriptor r p old) (HasSlot r.heap r.holder r.attr
    (.data old p.fields.writable p.fields.enumerable p.fields.configurable)) := Checks.slot _ _ _
  cases e with
  | absent => exact Checks.congr slot ⟨fun x => ⟨x,trivial⟩,And.left⟩
  | self =>
    exact Checks.congr (Checks.both (reference_checked r p.target) (Checks.both slot
      (Checks.both (Checks.test (r.value = old)) (Checks.get _ _ _))))
      ⟨fun ⟨a,b,c⟩ => ⟨b,a,c⟩,fun ⟨b,a,c⟩ => ⟨a,b,c⟩⟩
  | literal x => exact Checks.both slot (Checks.both (Checks.test (x = old)) (Checks.get _ _ _))

def prelude (r : Layout S) (p : IntrinsicVerify.Program) (s : Site) : Code S Unit :=
  seq (assertion r p.target p.expected)
    (seq (additional r p.target p.extra) (seq (choose r p.target p.selection)
      (fields r p (s.slot.raw r.value) p.fields.value)))

theorem prelude_checked (ok : Approved p s) (ready : Prepared r p s) :
    Checks r.heap (prelude r p s) (Observed r p s) :=
  Checks.congr (Checks.both (assertion_checked _ _ _)
    (Checks.both (additional_checked _ _ _) (Checks.both (choose_checked ok ready)
      (fields_checked _ _ _ _))))
    ⟨fun ⟨⟨a,b⟩,c,_,d,e⟩ => ⟨a,b,c,d,e⟩,
     fun obs => ⟨⟨obs.reference,obs.typeOf⟩,obs.next,trivial,obs.descriptor,obs.old⟩⟩

end JsProof.Test262.IntrinsicVerifyComposition
