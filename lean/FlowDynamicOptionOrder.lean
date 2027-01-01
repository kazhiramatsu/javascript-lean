import FlowDynamicOptionCall
import FlowModuleLocals
import FlowAsyncTasks
import Test262DynamicOptionOrder

/-!
Save the first push result, execute the second for its effect, create
the import promise, and only then render the saved length and inspect
the options. The rejection can arrive before or after observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicOptionComposition.Order
open DynamicOption.Order
open Flow.Linear (Code machine effect expansion fetch insist isolate)
open Flow (Runs)

abbrev Client := DynamicOption.Order.Program

def appendValue (text : Values.Text) : Code CallState Values.Number :=
  .read fun s => fetch (push s.log text) fun out =>
    .write {s with log := out.2} (.done out.1)

def key (n : Values.Number) : Code CallState Values.Text :=
  let options := DynamicOption.Options.raw (.scalar .undef)
  .read fun s => .write {s with tasks := s.tasks.alloc} <|
    .read fun _ => fetch (NumberText.render n) fun name =>
      (isolate (DynamicOption.realm options) (inspectOptions options name)).bind fun out =>
        match snapshot out with
        | (.request text [],[]) => .done text
        | _ => .blocked "expected request without attributes"

def send (x y : Values.Text) : Code CallState Values.Text :=
  (appendValue x).bind fun n => (appendValue y).bind fun _ => key n

theorem pushed_iff {s t : CallState} {text : Values.Text} {n : Values.Number} :
    Runs machine (appendValue text) s n t ↔
      push s.log text = some (n,t.log) ∧ s.tasks = t.tasks := by
  rw [Flow.Linear.runs_iff,appendValue,effect]
  constructor
  · rcases h : push s.log text with _|⟨a,u⟩
    · exact fun h => nomatch h
    · intro ok; cases ok; exact ⟨rfl,rfl⟩
  · rintro ⟨hit,kept⟩
    rw [hit]
    change some (n,CallState.mk s.tasks t.log) = _
    rw [kept]

theorem issued_eq (x y : Values.Text) :
    effect (send x y) {log := initial} = (operands x y >>= request) := by
  rw [issued,send]
  apply Flow.Linear.runs_iff.mp
  refine Flow.Runs.bind_iff.mpr ⟨.ofNat 1,{log := one x},pushed_iff.mpr ⟨push_first x,rfl⟩,
    Flow.Runs.bind_iff.mpr ⟨.ofNat 2,{log := two x y},pushed_iff.mpr ⟨push_next x y,rfl⟩,?_⟩⟩
  rw [Flow.Linear.runs_iff,key,effect,effect,effect,spelling]
  rfl

def checkEntry (k : Objects.Key) (expected : Values.Datum) : Code Store Unit :=
  .read fun h => insist (same h k expected) (.done ())

def asserts (p : Client) : Code Store Unit :=
  (checkEntry Objects.Assign.lengthKey (.number (.ofNat p.size))).bind fun _ =>
    (checkEntry (Objects.Assign.indexKey 0) (.text p.expectedFirst)).bind fun _ =>
      checkEntry (Objects.Assign.indexKey 1) (.text p.expectedSecond)

theorem check_iff {k : Objects.Key} {expected : Values.Datum} {s t : Store} :
    Runs machine (checkEntry k expected) s () t ↔ same s k expected = true ∧ s = t := by
  rw [checkEntry,Flow.Runs.read_iff]
  cases same s k expected with
  | false => exact ⟨fun h => (by cases h),fun h => (nomatch h.1)⟩
  | true =>
    change Runs machine (.done ()) s () t ↔ _
    rw [Flow.Runs.done_iff]
    exact ⟨fun h => ⟨rfl,h.2⟩,fun h => ⟨rfl,h.2⟩⟩

theorem asserts_iff {p : Client} {h : Store} :
    Runs machine (asserts p) h () h ↔ verify p h = true := by
  rw [asserts,Flow.Runs.bind_iff,verify,Bool.and_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟩,_,first,more⟩
    obtain ⟨a,rfl⟩ := check_iff.mp first
    obtain ⟨⟨⟩,_,second,third⟩ := Flow.Runs.bind_iff.mp more
    obtain ⟨b,rfl⟩ := check_iff.mp second
    exact ⟨⟨a,b⟩,(check_iff.mp third).1⟩
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨(),_,check_iff.mpr ⟨a,rfl⟩,Flow.Runs.bind_iff.mpr
      ⟨(),_,check_iff.mpr ⟨b,rfl⟩,check_iff.mpr ⟨c,rfl⟩⟩⟩

theorem watch_eq (s : Pool) :
    effect (AsyncTaskComposition.issue [.alloc,.on 0 ()]) s = (install s).map (Prod.mk ()) := by
  rw [AsyncTaskComposition.issue_eq]
  change ((s.alloc.subscribe 0 () >>= fun p => some p).map (Prod.mk ())) = _
  unfold install
  cases s.alloc.subscribe 0 () <;> rfl

def host (reason : Async.Value) (early : Bool) : Code Pool Unit :=
  let reject := ModuleLocals.commit fun s => refuse s (DynamicOption.ascii "1") reason
  let watch := AsyncTaskComposition.issue [.alloc,.on 0 ()]
  if early then reject.bind fun _ => watch else watch.bind fun _ => reject

theorem host_eq (s : Pool) (reason : Async.Value) (early : Bool) :
    effect (host reason early) s =
      (notify s (DynamicOption.ascii "1") reason early).map (Prod.mk ()) := by
  cases early with
  | true =>
    rw [host,notify]
    dsimp only
    rw [ite_eq_left rfl,ite_eq_left rfl]
    rw [Flow.Linear.sequence,ModuleLocals.commit_eq]
    rcases refuse s (DynamicOption.ascii "1") reason with _|p
    · rfl
    · exact watch_eq p
  | false =>
    rw [host,notify]
    change effect ((AsyncTaskComposition.issue [.alloc,.on 0 ()]).bind _) s =
      (install s >>= fun t => refuse t (DynamicOption.ascii "1") reason).map _
    rw [Flow.Linear.sequence,watch_eq]
    rcases install s with _|p
    · rfl
    · exact ModuleLocals.commit_eq (fun t => refuse t (DynamicOption.ascii "1") reason) p

end JsProof.Test262.DynamicOptionComposition.Order
