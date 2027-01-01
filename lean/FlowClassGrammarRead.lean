import FlowClassGrammarInstall
import Test262ClassGrammarObserve

/-!
An operand can construct a fresh instance. A getter executes on the
resolved receiver, and its updated heap is the starting point of the
next expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.GrammarFlow
open Values Objects ClassFlow Grammar
open Flow (Runs)
open Flow.Effect (Implements)

variable {h t : Store} {i : ObjectId} {v : JSVal}

def destination (d : Destination) : ProgramStep ObjectId :=
  match d.base with
  | .fresh => Flow.ObjectEffect.normal (make 1 d.name) .done
  | .ctor | .proto =>
    fetch (fun h => lookup d.name h.extra.classes) fun c =>
    .done (if d.base = .ctor then c.ctor else c.proto)

theorem destination_iff (d : Destination) :
    Implements machine (destination d) d.resolve := by
  intro h out t
  rw [destination,Destination.resolve]
  cases d.base with
  | ctor | proto =>
    dsimp only [fetch]
    rw [Runs.read_iff]
    cases lookup d.name h.extra.classes with
    | none => exact Implements.blocked _
    | some => exact Implements.done _
  | fresh =>
    rw [Flow.ObjectEffect.normal_iff]
    constructor
    · rintro ⟨_,_,run,last⟩
      cases last
      have created : construct (applyCode 1) h d.name = some (.normal out,t) :=
        (make_iff 1 _).mp run
      rw [created]; rfl
    · cases created : construct (applyCode 1) h d.name with
      | none => intro bad; cases bad
      | some pair =>
        obtain ⟨result,u⟩ := pair
        cases result with
        | normal obj =>
          intro ok; cases ok
          exact ⟨_,_,(make_iff 1 _).mpr created,.done⟩
        | _ => intro bad; cases bad

def read (i : ObjectId) : Descriptor → ProgramStep JSVal
  | .data v .. => .done v
  | .accessor none .. => .done .undef
  | .accessor (some id) .. =>
    Flow.ObjectEffect.normal (send 1 id i .undef) fun value => .done (.primitive value)

theorem read_iff (i : ObjectId) (d : Descriptor) :
    Implements machine (read i d) (fun h => Grammar.readDescriptor h i d) := by
  intro h out t
  cases d with
  | data => exact Implements.done _
  | accessor get =>
    cases get with
    | none => exact Implements.done _
    | some id =>
      dsimp only [read,Grammar.readDescriptor]
      rw [Flow.ObjectEffect.normal_iff]
      constructor
      · rintro ⟨_,_,op,last⟩
        cases last
        rw [(calls 1 id i .undef).mp op]
        rfl
      · cases applied : applyCode 1 id i .undef h with
        | none => intro bad; cases bad
        | some pair =>
          obtain ⟨c,u⟩ := pair
          cases c with
          | normal v =>
            intro ok; cases ok; exact ⟨_,_,(calls 1 id i .undef).mpr applied,.done⟩
          | _ => intro bad; cases bad

def reference (r : Grammar.Reference) : ProgramStep JSVal :=
  (destination r.source).bind fun i =>
  fetch (fun h => h.node i) fun obj =>
  choose (nameKey r.key) fun k =>
  choose (obj.own k) (read i)

theorem reference_iff (r : Grammar.Reference) :
    Implements machine (reference r) r.read := by
  rw [reference]
  refine then_iff (destination_iff r.source)
    (g := fun i h => do
      let o ← h.node i
      let k ← nameKey r.key
      Grammar.readDescriptor h i (← o.own k)) ?_
  intro i s a t
  dsimp only [fetch]
  rw [Runs.read_iff]
  cases s.node i with
  | none => exact Implements.blocked _
  | some o =>
    dsimp only [choose,Option.bind_eq_bind,Option.bind_some]
    cases nameKey r.key with
    | none => exact Implements.blocked _
    | some k =>
      dsimp only [choose,Option.bind_some]
      cases o.own k with
      | none => exact Implements.blocked _
      | some d => exact read_iff i d

def operand : Operand → ProgramStep JSVal
  | .number n => .done (.primitive (.number (.ofNat n)))
  | .reference r => reference r

theorem operand_iff (a : Operand) :
    Implements machine (operand a) (fun h => a.evaluate h) := by
  cases a with
  | number => exact Implements.done _
  | reference r => exact reference_iff r

end JsProof.Test262.Classes.GrammarFlow
