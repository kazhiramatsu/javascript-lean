import FlowTemporalWrongGetter

/-!
The calendar field precedes the first ordinary field except for clock
arguments. A getter here cannot yield the universally observed undefined
read required by the bare-object path. The two branches are disjoint.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrongComposition
open Objects Objects.Temporal TemporalWrong
open TemporalInvalid (Site Realm Fixture Attempt Shared)
open TemporalTypes (Fault Part Global TypeErrorInfo)
open GeneratorMeta (V key ascii str)
open Values (Text Datum Number)
open Like (Target Route)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w u z t : World S} {x v opt : V} {r : Realm}
  {s : Site} {e : TypeErrorInfo} {i j fn getter ctor : ObjectId} {a : Attempt}
  {strict dynamic enabled : Bool} {p : TemporalWrong.Program} {g : Group}
  {route : Route} {target : Target} {k : Part} {fields : List Part} {fault : Fault}
  {xs ys : List Attempt} {vs : List V} {rows : List Row} {label : Text}


def remaining (target : Target) := (untilMissing target).drop (leading target).length

theorem parts :
    untilMissing target = leading target ++ remaining target ∧
    first target ∈ remaining target := by
  cases target <;> exact ⟨rfl,.head _⟩

theorem read_append {ks fs : List Part} :
    Reads w i (ks ++ fs) ↔ Reads w i ks ∧ Reads w i fs := by
  induction ks with
  | nil => exact ⟨fun h => ⟨.nil,h⟩,And.right⟩
  | cons k ks ih =>
    rw [List.cons_append]
    constructor
    · intro h
      cases h with
      | more field tail =>
        have pair := ih.mp tail
        exact ⟨.more field pair.1,pair.2⟩
    · rintro ⟨left,right⟩
      cases left with
      | more field tail => exact .more field (ih.mpr ⟨tail,right⟩)

theorem no_getter (ok : Reads w i (remaining target)) : getterAt w target i = none := by
  cases found : getterAt w target i with
  | none => rfl
  | some g =>
    obtain ⟨_,_,_,_,node,own⟩ := getter_iff.mp found
    obtain ⟨_,path,access⟩ := seen ok parts.2 TemporalWorld.refuse
    cases path.deterministic (.own (n:=0) node own)
    have bad := Objects.read_iff.mp access
    cases bad

def brand (target : Target) (i getter : ObjectId) : Code S Unit :=
  .read fun w =>
    let callbacks := handle w target getter TemporalWorld.refuse (fun _ _ h => (.normal .undef,h))
    match Objects.get callbacks w.heap i (first target).key (.object i) 1 with
    | some (.typeError,_) => .done ()
    | _ => .blocked "first getter did not reject the receiver"

theorem brand_iff (empty : w.internal i = none) (has : getterAt w target i = some getter) :
    Runs sys (brand target i getter) w () t ↔ w = t := by
  rw [brand,Runs.read_iff]
  dsimp only
  rw [get_iff.mp (unbranded_throw empty (getter_iff.mp has) TemporalWorld.refuse
    (fun _ _ h => (.normal .undef,h)))]
  exact ⟨(fun run => by cases run; rfl),fun eq => by cases eq; exact .done⟩

end JsProof.Test262.TemporalWrongComposition
