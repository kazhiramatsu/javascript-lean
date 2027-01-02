import Test262StatementPair
import JModelStatementList
import FlowClassLinearGuard
import FlowLinearGuard

/-!
Reserve the lexical names for the entire list before executing the
first statement. A function declaration creates its object at entry.
A class declaration creates it later, under the inner class name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.PairRun
open Test262 Test262.StatementPair
open GeneratorMeta (V num key str unpack repack)
open Flow (Runs)
open Flow.Linear (Code machine effect fetch fetching require require_iff)
variable {s t u w : StatementPair.Frame} {p : StatementPair.Program}
  {place : Place} {head : StatementPair.Head} {tail : StatementPair.Last}
  {slot value : Option V} {strict : Bool} {src input : String}

def reserve (place : Place) (p : StatementPair.Program) : Code StatementPair.Frame Unit :=
  .read fun h =>
    fetch (reserveClass place p.first h.env) fun withClass =>
    fetch (reserveGroup place p.last withClass) fun env =>
    match p.first with
    | .fn =>
      let (i,t) := FunctionNew.ordinary h.heap "fn" 0
      fetch (bindFunction place env (.object i)) fun ready => .write ⟨t,ready,none⟩ (.done ())
    | _ => .write ⟨h.heap,env,none⟩ (.done ())

theorem reserve_iff : Runs machine (reserve place p) s () t ↔ prepare place p s = some t := by
  obtain ⟨a,z⟩ := p
  rw [reserve,Runs.read_iff,fetching,prepare]
  constructor
  · rintro ⟨_,first,next⟩
    obtain ⟨_,last,body⟩ := fetching.mp next
    apply repack first
    apply repack last
    cases a with
    | fn =>
      obtain ⟨_,hit,done⟩ := fetching.mp body
      obtain ⟨_,rfl⟩ := Runs.done_iff.mp (Runs.write_iff.mp done)
      exact repack hit rfl
    | _ =>
      obtain ⟨_,rfl⟩ := Runs.done_iff.mp (Runs.write_iff.mp body)
      rfl
  · intro ok
    obtain ⟨_,first,ok⟩ := unpack ok
    obtain ⟨_,last,ok⟩ := unpack ok
    refine ⟨_,first,fetching.mpr ⟨_,last,?_⟩⟩
    cases a with
    | fn =>
      obtain ⟨_,hit,ok⟩ := unpack ok
      cases ok
      exact fetching.mpr ⟨_,hit,.write .done⟩
    | _ => cases ok;exact .write .done

def first : StatementPair.Head → Code StatementPair.Frame (Option V)
  | .cls => .read fun s =>
    let (i,h) := makeClass s.heap
    fetch ((enterClass s.env).initialize (key "C") (.object i)) fun _ =>
    fetch (s.env.initialize (key "C") (.object i)) fun env =>
    .write {s with heap := h,env} (.done none)
  | head => .done head.slot

theorem first_iff :
    Runs machine (first head) s slot t ↔ head.run s = some t ∧ head.slot = slot := by
  cases head with
  | cls =>
    rw [first,Runs.read_iff,fetching,Head.run,introduction]
    constructor
    · rintro ⟨_,inner,rest⟩
      obtain ⟨_,outer,done⟩ := fetching.mp rest
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp (Runs.write_iff.mp done)
      exact ⟨repack inner (repack outer rfl),rfl⟩
    · rintro ⟨ok,rfl⟩
      obtain ⟨_,inner,ok⟩ := unpack ok
      obtain ⟨_,outer,ok⟩ := unpack ok
      cases ok
      exact ⟨_,inner,fetching.mpr ⟨_,outer,.write .done⟩⟩
  | _ =>
    change Runs machine (.done _) s slot t ↔ some s = some t ∧ _
    rw [Runs.done_iff,and_comm]
    exact and_congr ⟨congrArg some,Option.some.inj⟩ Iff.rfl

end JsProof.JSCert.Registered.PairRun
