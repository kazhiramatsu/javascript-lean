import Test262AtomicViewsCache

/-!
A successful finite-word calculation replays against every backing store
consistent with the known slots. Full-width writes are independent of the
actual prior word. No unknown input is supplied to a read-modify-write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicViews
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element View Witness Fixed)
open Objects.DataViews (Bytes Span Format residue)
open TypedArrayResize (format)
open AtomicCell (Scalar Step Reply Record Transfer Serial lane)

structure Realizes (e : Element) (little : Bool) (h : Bytes) (k : Cache) : Prop where
  shared : ∀ i w, k.active = some (i,w) → (span e little i).read h = w
  sample : ∀ w, k.sample = some w → (comparison e little).read h = w

theorem fresh (e : Element) (little : Bool) (h : Bytes) : Realizes e little h {} :=
  ⟨fun _ _ a => (by cases a),fun _ a => by cases a⟩

theorem Realizes.read (ok : Realizes e little h k) (got : k.observe i = some w) :
    (span e little i).read h = w := by
  obtain ⟨⟨j,v⟩,entry,rest⟩ := unpack got
  obtain ⟨_,guarded,eq⟩ := unpack rest
  cases eq
  rw [guard] at guarded
  split at guarded
  next same => cases same; exact ok.shared _ _ entry
  next => cases guarded

theorem blind (ok : Transfer f 0 (.write a x) r) (actual : Nat) :
    Transfer f actual (.write a x) r := by
  cases ok with
  | write converted => exact .write converted

theorem Realizes.transfer (ok : Realizes e little h k) (got : k.input i s = some w)
    (step : Transfer (format e) w s r) :
    Transfer (format e) ((span e little i).read h) s r := by
  cases s with
  | write =>
    cases got
    exact blind step _
  | _ => rw [ok.read (i:=i) got]; exact step

def memory (h : Bytes) (a : Span) (s : Step) (r : Reply) : Record :=
  ⟨⟨s,.discard⟩,a.read h,r⟩

def Expect.Observed (e : Element) (little : Bool) (h : Bytes) (n : Int) : Expect → Prop
  | .discard => True
  | .literal v _ => (format e).box n = v.value
  | .control _ => (format e).box n = (format e).decode ((comparison e little).read h)

theorem Realizes.observed (ok : Realizes e little h k) (integer : lane e = true)
    (check : Expect.check k (format e) n claim = true) (i : Nat) (r : Record) :
    claim.Observed e little (r.commit (span e little i) h) n := by
  cases claim with
  | discard => exact True.intro
  | literal x _ => exact AtomicCell.expected_sound check
  | control =>
    cases out : k.sample <;> rw [Expect.check,out] at check
    · cases check
    rw [Expect.Observed,r.framed _ (apart e little i).1,ok.sample _ out,
      AtomicCell.decoded (AtomicCell.lane_integer integer)]
    exact congrArg (format e).box (of_decide_eq_true check)

/-- Values are compared after evaluation of the first argument, including
its memory effects. A control read therefore uses the resulting bytes. -/
inductive Accessed (e : Element) (little : Bool) (h : Bytes) : Instruction → Bytes → Prop where
  | sample : Transfer (format e) ((comparison e little).read h) (.write false x) r →
      Accessed e little h (.sample x)
        ((memory h (comparison e little) (.write false x) r).commit (comparison e little) h)
  | shared : i < 20 → Transfer (format e) ((span e little i).read h) step r →
      Expect.Observed e little ((memory h (span e little i) step r).commit (span e little i) h)
        r.result claim →
      Accessed e little h (.shared i step claim)
        ((memory h (span e little i) step r).commit (span e little i) h)

theorem Updated.realize (ok : Updated e k op t) (integer : lane e = true)
    (matchesState : Realizes e little h k) :
    ∃ bytes, Accessed e little h op bytes ∧ Realizes e little bytes t := by
  cases ok with
  | @sample x r write =>
    let area := comparison e little
    let record := memory h area (.write false x) r
    have actual := blind write (area.read h)
    have checked : record.Checked (format e) := ⟨actual,rfl⟩
    refine ⟨_,.sample actual,?_,?_⟩
    · intro i w alive
      exact (record.framed h (apart e little i).2).trans (matchesState.shared i w alive)
    · intro w saved
      cases saved
      exact Record.observes checked (widths e little 0).2 rfl
  | @shared i s w r claim bound get step checked =>
    let area := span e little i
    let record := memory h area s r
    have actual := matchesState.transfer get step
    have verified : record.Checked (format e) := ⟨actual,rfl⟩
    refine ⟨_,.shared bound actual (matchesState.observed integer checked i record),?_,?_⟩
    · intro j x alive
      cases alive
      exact Record.observes verified (widths e little i).1 rfl
    · intro x saved
      exact (record.framed h (apart e little i).1).trans (matchesState.sample x saved)

inductive History (e : Element) (little : Bool) : Bytes → List Instruction → Bytes → Prop where
  | nil : History e little h [] h
  | cons : Accessed e little h x k → History e little k xs t → History e little h (x::xs) t

theorem Executed.realize (ok : Executed e k ops t) (integer : lane e = true)
    (matchesState : Realizes e little h k) :
    ∃ bytes, History e little h ops bytes ∧ Realizes e little bytes t := by
  induction ok generalizing h with
  | nil => exact ⟨_,.nil,matchesState⟩
  | cons step _ ih =>
    obtain ⟨_,first,post⟩ := step.realize integer matchesState
    obtain ⟨_,rest,after⟩ := ih post
    exact ⟨_,.cons first rest,after⟩

end JsProof.Test262.AtomicViews
