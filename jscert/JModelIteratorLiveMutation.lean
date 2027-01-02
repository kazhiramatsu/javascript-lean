import JModelIteratorLiveInstalled

/-!
Rebinding next cannot redirect its cached method. Rebinding return redirects the next close to the newly allocated method. Both calls pass the original receiver and zero arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorReplacement
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data Response)
open GeneratorMeta (V key guarded)
open Iteration.Helper (Request)
open IteratorClosure (on closedKey)
open IteratorLive (Body Definition Table Setup Command Wanted)
open IteratorFrom (ObjectResult initial)
open IteratorObserved (Field Fields)
variable {i j fn : ObjectId} {h t : Memory} {result : Objects.Completion V}
  {b : Body} {self v : V} {args : List V} {q : Request} {fixed : Bool} {fs : Table}
  {s z : IteratorLive.State} {st : Setup} {a : Definition} {cmd : Command}
  {commands : List Command} {p : IteratorLive.Program} {out : Response} {want : Wanted}
variable {r : Iteration.Record}

theorem fresh_lookup (set : Replace s q (some b) z) :
    z.table.lookup s.heap.nodes.length = some b := by
  have same : (s.heap.nodes.length == s.heap.nodes.length) = true := decide_eq_true rfl
  rw [(fresh_method set).1,List.lookup_cons,same]

theorem invoked {body : Body} (key : fs.lookup fn = some body)
    (eq : out = IteratorLive.call i fs fn (.object j) [] h) (valid : (data out.2).invalid = false) :
    Ends (invoke i body (.object j) []) h out.1 out.2 := by
  have present : Ends (fire i fs fn (.object j) []) h out.1 out.2 :=
    Flow.Linear.trace_iff.mpr ((fire_eq _ _ _ _ _ _).trans (congrArg some eq.symm))
  obtain ⟨b,entry,run⟩ := clean present valid
  cases Option.some.inj (entry.symm.trans key)
  exact run

theorem next_uses {body : Body} (slot : s.handle.slot = some r)
    (value : r.method = .object fn) (method : s.table.lookup fn = some body)
    (ok : Perform fixed s .next out) :
    Ends (invoke s.receiver body (.object r.iterator) []) s.heap out.1 out.2 := by
  apply invoked method _ ok.2.2
  have hit := next slot ok
  rw [value,Keyed.Constructor.call] at hit
  have enabled : (IteratorLive.hooks s.receiver s.table).callable s.heap fn = true := by
    change (s.table.lookup fn).isSome = true
    rw [method]
    rfl
  rw [enabled,ite_eq_left rfl] at hit
  exact hit

theorem cached {old : Body} (set : Replace s .next (some b) z)
    (slot : s.handle.slot = some r) (value : r.method = .object fn)
    (before : s.table.lookup fn = some old) (earlier : fn < s.heap.nodes.length)
    (ok : Perform fixed z .next out) :
    Ends (invoke z.receiver old (.object r.iterator) []) z.heap out.1 out.2 :=
  next_uses (by rw [← (fresh_method set).2,slot]) value (retains set before earlier) ok

theorem after {body : Body} (known : fs.lookup fn = some body) :
    Iteration.From.afterReturn (IteratorLive.hooks i fs) root j (.normal (.object fn),h) =
      IteratorLive.call i fs fn (.object j) [] h := by
  have enabled : (IteratorLive.hooks i fs).callable h fn = true := by
    change (fs.lookup fn).isSome = true
    rw [known]
    rfl
  rw [Iteration.From.afterReturn,Assignment.Closing.invoke,ite_eq_left enabled]
  change Iteration.From.finish root
    (Outcome.map some (IteratorLive.call i fs fn (.object j) [] h)) = _
  cases IteratorLive.call i fs fn (.object j) [] h with
  | mk tag t => cases tag <;> rfl

theorem current (set : Replace s .leave (some b) z) (slot : s.handle.slot = some r)
    (target : r.iterator = s.receiver) (ok : Perform fixed z .leave out) :
    Ends (invoke z.receiver b (.object z.receiver) []) z.heap out.1 out.2 := by
  obtain ⟨got,read,value⟩ := leave (by rw [← (fresh_method set).2,slot]) ok
  have same : r.iterator = z.receiver := by
    obtain ⟨_,_,_,_,owner,_⟩ := set
    exact target.trans owner
  rw [same] at read value
  obtain ⟨tag,t⟩ := got
  obtain ⟨rfl,rfl⟩ := AsyncMachine.unique read (replaced_read set _)
  rw [after (fresh_lookup set)] at value
  exact invoked (fresh_lookup set) value ok.2.2

end JsProof.JSCert.Registered.IteratorReplacement
