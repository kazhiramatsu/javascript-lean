import FlowClassAccessMachine
import FlowClassOrderFrame

/-! Build the class/prototype pair in source order. A literal gets a
    single receiver, whereas each class access creates a new instance
    whose prototype comes from the constructor's actual property. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedAccess.AccessFlow
open Objects (ObjectId Key Found Descriptor)
open ComputedOrder (Atom)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.OrdinaryAccess

variable {f : Layout} {h t : Store}
open ComputedOrder.OrderFlow (unpack repack)

def frame (g : Group) : Command Layout :=
  if g.isClass then
    (fresh {}).bind fun c =>
    (fresh {}).bind fun p =>
    (edit (fun s => put s c (.string ((bytes "length").map Char.toNat))
      (.full (.data (.primitive (.number (.ofNat 0))) false false true))) ()).bind fun _ =>
    (edit (fun s => put s c (.string ((bytes "name").map Char.toNat))
      (.full (.data (.primitive (.text ((bytes g.binding).map Char.toNat))) false false true)))
      ()).bind fun _ =>
    (edit (fun s => put s c ComputedReserved.Name.prototype.key
      (.full (.data (.object p) false false false))) ()).bind fun _ =>
    edit (fun s => put s p ComputedReserved.Name.ctor.key
      (.full (.data (.object c) true false true))) ⟨some c,p⟩
  else (fresh {}).bind fun id => .done ⟨none,id⟩

theorem frame_iff {g} : Runs machine (frame g) h f t ↔ begin h g = some (f,t) := by
  unfold frame begin
  cases g.isClass with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [allocated,Runs.done_iff]
    constructor
    · exact fun eq => congrArg some ((Prod.mk.injEq ..).mpr eq)
    · exact fun eq => (Prod.mk.injEq ..).mp (Option.some.inj eq)
  | true =>
    simp only [↓reduceIte]
    rw [allocated,allocated,edited]
    constructor
    · rintro ⟨_,length,more⟩
      obtain ⟨_,name,more⟩ := edited.mp more
      obtain ⟨_,proto,last⟩ := edited.mp more
      exact repack length (repack name (repack proto (edit_iff.mp last)))
    · intro started
      obtain ⟨_,length,more⟩ := unpack started
      obtain ⟨_,name,more⟩ := unpack more
      obtain ⟨_,proto,last⟩ := unpack more
      exact ⟨_,length,edited.mpr ⟨_,name,edited.mpr ⟨_,proto,edit_iff.mpr last⟩⟩⟩

def instanceFor : Reply → Command ObjectId
  | .normal (.object p) => fresh {prototype := some p}
  | _ => .blocked "unavailable prototype"

def receive (f : Layout) : Command ObjectId :=
  match f.ctor with
  | none => .done f.owner
  | some c => .read fun s =>
    (get fire c ComputedReserved.Name.prototype.key (.object c) s.nodes.length).bind instanceFor

theorem receive_iff {id} :
    Runs machine (receive f) h id t ↔ receiver f h = some (id,t) := by
  unfold receive receiver
  cases f.ctor with
  | none =>
    rw [Runs.done_iff]
    constructor
    · exact fun eq => congrArg some ((Prod.mk.injEq ..).mpr eq)
    · exact fun eq => (Prod.mk.injEq ..).mp (Option.some.inj eq)
  | some c =>
    rw [Runs.read_iff,Runs.bind_iff]
    constructor
    · rintro ⟨out,_,seen,last⟩
      have eq := (get_iff dispatch ..).mp seen
      refine repack eq ?_
      rcases out with ⟨_|_|_⟩|_|_ <;> try solve | cases last
      rw [instanceFor,fresh,Runs.read_iff,Runs.write_iff,Runs.done_iff] at last
      exact congrArg some ((Prod.mk.injEq ..).mpr last)
    · intro eq
      obtain ⟨⟨out,next⟩,seen,last⟩ := unpack eq
      refine ⟨_,_,(get_iff dispatch ..).mpr seen,?_⟩
      rcases out with ⟨_|_|_⟩|_|_ <;> try solve | cases last
      rw [instanceFor,fresh,Runs.read_iff,Runs.write_iff,Runs.done_iff]
      exact (Prod.mk.injEq ..).mp (Option.some.inj last)

end JsProof.Test262.ComputedAccess.AccessFlow
