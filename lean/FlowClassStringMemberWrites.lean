import FlowClassFactoryMember
import FlowClassLinearGuard

/-! Construction uses a fresh own data property, while assignment may follow an inherited setter. The mechanisms are distinct even when the resulting values coincide. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.MemberWrite
open Objects
open Objects.Strings.Member (Mode Wrote fields)
open Linear (machine Code fetch insist insisting fetching)
variable {S : Type} {fire : OrdinaryAccess.Dispatcher S Empty Empty} {call : Calls S}
  {i : ObjectId} {k : Key} {v : Objects.Value} {h t : Heap S}

def define (i : ObjectId) (k : Key) (v : Objects.Value) : Code (Heap S) Unit :=
  .read fun h => fetch (h.node i) fun o =>
    insist (decide (o.own k = none)) <|
    fetch (Properties.define o k (fields v)) fun next =>
      .write (h.setNode i next) (.done ())

theorem define_iff : Runs machine (define i k v) h () t ↔ Strings.Member.Created h i k v t := by
  rw [define,Runs.read_iff,fetching]
  constructor
  · rintro ⟨o,node,rest⟩
    obtain ⟨free,next⟩ := insisting.mp rest
    obtain ⟨updated,ok,done⟩ := fetching.mp next
    rw [Runs.write_iff] at done
    cases done
    exact ⟨o,updated,node,of_decide_eq_true free,Properties.define_iff.mp ok,rfl⟩
  rintro ⟨o,updated,node,free,ok,rfl⟩
  exact ⟨o,node,insisting.mpr ⟨decide_eq_true free,
    fetching.mpr ⟨updated,Properties.define_iff.mpr ok,.write .done⟩⟩⟩

def put (fire : OrdinaryAccess.Dispatcher S Empty Empty) (i : ObjectId) (k : Key) (v : Objects.Value)
    : Mode → Code (Heap S) Unit
  | .literal => define i k v
  | .assignment =>
    (OrdinaryAccess.set fire i k v (.object i) 3).bind fun
      | .normal true => .done ()
      | _ => .blocked "unsuccessful property write"

theorem put_iff (ok : OrdinaryAccess.Dispatches machine fire call) {mode} :
    Runs machine (put fire i k v mode) h () t ↔ Wrote call h i k v mode t := by
  cases mode with
  | literal =>
    rw [put,define_iff]
    constructor
    · exact Wrote.literal
    intro w
    cases w with
    | literal made => exact made
  | assignment =>
    rw [put,Runs.bind_iff]
    constructor
    · rintro ⟨out,u,step,next⟩
      rcases out with (_|_)|_|_ <;> cases next
      exact .assignment (Objects.set_iff.mpr ((OrdinaryAccess.set_iff ok ..).mp step))
    intro w
    cases w with
    | assignment set =>
      exact ⟨_,_,(OrdinaryAccess.set_iff ok ..).mpr (Objects.set_iff.mp set),.done⟩

end JsProof.Flow.MemberWrite
