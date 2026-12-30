import ObjectIntlPluralOrder
import Test262IntlResultOrderRealm

/-!
Pass explicit undefined as the locale list, and use the actual merged object for option lookups. The two editions only differ in whether PluralRules reads the notation fields.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralOrder
open Values Objects


open Objects.Intl
open Objects.Intl.PluralOrder
open IntlConstruction (calls root ctor proto initial ops)
open IntlResultOrder.Scene (ordinary indexOps)
abbrev Store := Objects.Heap Unit

def frame (c : Cell) : Store := ((initial (service c.number)).allocate c.merged).2
def start (c : Cell) := (frame c).allocate (ConstructorRealm.instanceObject proto)
def args : List Objects.Value := [.undef,.object 11]

theorem selected (c : Cell) : IntlConstruction.Selected (service c.number) (frame c) := by
  apply IntlConstruction.selected
  cases c <;> kernel_rfl

theorem allocate (c : Cell) :
    instanceAt (ops (frame c)) (fun _ => proto) ctor (frame c) =
      some (.normal (start c).1,(start c).2) := by
  have got : Get (ops (frame c)).calls (frame c) ctor ConstructorRealm.protoKey (.object ctor)
      (ops (frame c)).fuel (.normal (.object proto),frame c) := (selected c).prototype
  rw [instanceAt,ConstructorRealm.own_object got]
  rfl

def issued (c : Cell) (A : Type) (next : Resolve.Continue Unit A) :=
  Allocate.begin (service c.number) ctor (some ctor) args (frame c)
    (Allocate.ordinary (ops (frame c))) (ops (frame c)) (fun _ => proto)
    (fun i _ => Resolve.start (service c.number) indexOps .undef (.object 11) next i)

theorem native (c : Cell) (A : Type) (next : Resolve.Continue Unit A) :
    issued c A next = next (start c).1 [] (.object 11) (start c).2 := by
  rw [issued,Allocate.begin,invoked,Allocate.ordinary_agrees,allocate]
  cases c <;> rfl

theorem parent (c : Cell) : (start c).2.node 0 = some ordinary := by cases c <;> rfl

theorem looked (c : Cell) (k : String) (mem : k ∈ Options.names (service c.number)) :
    Get calls (start c).2 11 (Options.field k) (.object 11) 2
      (.normal (Digits.Access.peek c.merged k),(start c).2) := by
  have node : (start c).2.node 11 = some c.merged := by cases c <;> rfl
  have lit : Digits.Access.Plain c.merged := Digits.Access.plain _
  have clean : ordinary.own (Options.field k) = none :=
    of_decide_eq_true ((Values.checked_all _ _).mp (IntlResultOrder.Scene.clean _) k mem)
  rcases lit.2 (Options.field k) with missing|⟨v,own⟩
  · rw [Digits.Access.peek,missing]
    exact ⟨none,.parent node missing lit.1 (.missing (parent c) clean rfl),.absent⟩
  · rw [Digits.Access.peek,own]
    exact ⟨some ⟨_,.fresh v⟩,.own node own,.data⟩

def schedule (c : Cell) (modern : Bool) :=
  let all := Options.names (service c.number)
  if c.number || modern then all
  else all.filter fun k => decide (k ≠ "notation" ∧ k ≠ "compactDisplay")

theorem walk (c : Cell) (modern : Bool) :
    Digits.Access.Walk calls (start c).2 11 c.merged (schedule c modern) := by
  have aux (xs : List String) (sub : ∀ k ∈ xs, k ∈ Options.names (service c.number)) :
      Digits.Access.Walk calls (start c).2 11 c.merged xs := by
    induction xs with
    | nil => exact .done
    | cons k xs ih =>
      exact .next (looked _ _ (sub k (.head _))) (ih (fun x hit => sub x (.tail _ hit)))
  apply aux
  intro name hit
  rw [schedule] at hit
  split at hit
  · exact hit
  · exact (List.mem_filter.mp hit).1

end JsProof.Test262.IntlPluralOrder
