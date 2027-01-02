import FlowResizeStableObserve

/-! Compare the scalar result, filtered array or callback log as
required by the helper. For map the callback log and the array
contents are independent observations. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeStable
open IteratorStable (Handler Query Expected Context converted increment collected resultId)
open IteratorResizeCallback (State Memory initial callbackId concrete)
open IteratorRegrow (Views)
open IteratorResize (Buffer Image Region)
open Flow.Linear (Code machine effect fetch require require_iff insist test isolate)
open Flow (Runs)
open Objects.ArrayCallback (Method Trail)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.Iteration
open Values (Datum)
open GeneratorMeta (V)
open TypedArrayResize (format)
open DataViewFlow (Trace)
variable {q : Query} {m : Method} {fn : Handler} {c : Context} {vs : Views}
  {s : Buffer} {e : Element} {le big : Bool} {b : Block}
  {i n : Nat} {v : V} {h t : Memory} {out : Trail State}
open Flow.IndexedRead (check check_iff)
open IteratorStable (numbers)
variable {want : Expected}

def normalize : List Datum → Code Memory (List Datum)
  | [] => .done []
  | d::ds => fetch (converted true (.primitive d)) fun x =>
    (normalize ds).bind fun ys => .done (x::ys)

theorem normalized (ds : List Datum) (h : Memory) :
    effect (normalize ds) h = (numbers ds).map (fun xs => (xs,h)) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [normalize,Flow.Linear.lookup,numbers]
    cases converted true (.primitive d) with
    | none => rfl
    | some x =>
      change effect ((normalize ds).bind fun ys => .done (x::ys)) h =
        (do let ys ← numbers ds; pure (x::ys) : Option (List Datum)).map _
      rw [Flow.Linear.sequence,ih]
      cases numbers ds <;> rfl

def output (m : Method) (v : V) : Code Memory Unit :=
  if m = .map then require (v = .object resultId)
    (.read fun h => mapped resultId 0 h.extra.logRev.reverse) else .done ()

theorem output_iff : Runs machine (output m v) h () t ↔
    (m = .map → v = .object resultId ∧ IteratorStable.Mapped h resultId 0 h.extra.logRev.reverse) ∧ h = t := by
  rw [output]
  by_cases eq : m = .map
  · rw [ite_eq_left eq,require_iff,Runs.read_iff,mapped_iff]
    exact ⟨fun ⟨a,b,c⟩ => ⟨fun _ => ⟨a,b⟩,c⟩,fun ⟨seen,post⟩ => ⟨(seen eq).1,(seen eq).2,post⟩⟩
  · rw [ite_eq_right eq,Runs.done_iff]
    exact ⟨fun x => ⟨fun e => False.elim (eq e),x.2⟩,fun x => ⟨rfl,x.2⟩⟩

def verify (m : Method) (v : V) : Expected → Code Memory Unit
  | .scalar conv d => require (converted conv v = some d) (.done ())
  | .filtered conv ds =>
    require (v = .object resultId) <|
      (check resultId Objects.Assign.lengthKey (ArrayFrom.index ds.length)).bind fun _ =>
        filtered resultId conv 0 ds
  | .captured ds => (output m v).bind fun _ => .read fun h =>
    (normalize (collected m h)).bind fun actual => require (actual = ds) (.done ())

theorem verify_iff : Runs machine (verify m v want) h () t ↔
    want.Verified m h v ∧ h = t := by
  cases want with
  | scalar =>
    rw [verify,Expected.Verified,require_iff,Runs.done_iff]
    exact ⟨fun x => ⟨x.1,x.2.2⟩,fun x => ⟨x.1,rfl,x.2⟩⟩
  | filtered =>
    rw [verify,Expected.Verified,require_iff,Runs.bind_iff]
    constructor
    · rintro ⟨same,⟨⟩,_,len,more⟩
      obtain ⟨size,rfl⟩ := check_iff.mp len
      obtain ⟨seen,last⟩ := filtered_iff.mp more
      exact ⟨⟨same,size,seen⟩,last⟩
    · rintro ⟨⟨same,size,seen⟩,last⟩
      exact ⟨same,(),_,check_iff.mpr ⟨size,rfl⟩,filtered_iff.mpr ⟨seen,last⟩⟩
  | captured =>
    rw [verify,Expected.Verified,Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,_,initial,run⟩
      obtain ⟨head,rfl⟩ := output_iff.mp initial
      rw [Runs.read_iff,Runs.bind_iff] at run
      obtain ⟨ys,_,got,more⟩ := run
      obtain ⟨rfl,leaf⟩ := require_iff.mp more
      cases leaf
      rw [Flow.Linear.runs_iff,normalized] at got
      cases eq : numbers (collected m h) <;> rw [eq] at got
      · cases got
      · cases got;exact ⟨⟨head,rfl⟩,rfl⟩
    · rintro ⟨⟨head,log⟩,rfl⟩
      refine ⟨(),_,output_iff.mpr ⟨head,rfl⟩,.read (Runs.bind_iff.mpr
        ⟨_,_,?_,require_iff.mpr ⟨rfl,.done⟩⟩)⟩
      rw [Flow.Linear.runs_iff,normalized,log];rfl

end JsProof.Test262.ResizeStable
