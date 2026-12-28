import ObjectRegExpReference

/-! GetSubstitution. The input cursor moves over the template only.
Each named reference runs a fresh Get and optional ToString in the
current heap. Literal output cannot recursively trigger another read. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpReplace
open Values (Text)
open RegExpExec (Ops)
open Outcome (after Follows)

variable {S : Type} {ops : Ops S} {h t : Heap S} {s : Text} {m : Material}
  {g : Option ObjectId}

def evaluate (ops : Ops S) (h : Heap S) : Piece → Option (Outcome S Text)
  | .fixed text => some (.normal text,h)
  | .field i name => after (RegExpExec.get ops h i (.string name)) fun v t =>
      after (convert ops v t) fun d u => some (.normal (d.getD []),u)

def Evaluated (ops : Ops S) (h : Heap S) : Piece → Outcome S Text → Prop
  | .fixed text,out => (Completion.normal text,h) = out
  | .field i name,out => Follows (RegExpExec.Read ops h i (.string name))
      (fun v t => Follows (Converted ops v t) fun d u r =>
        (Completion.normal (d.getD []),u) = r) out

theorem evaluate_iff : evaluate ops h ref = some out ↔ Evaluated ops h ref out := by
  cases ref with
  | fixed => exact ⟨Option.some.inj,congrArg some⟩
  | field =>
    exact Outcome.after_iff (fun _ => RegExpExec.read_iff)
      fun _ _ => Outcome.after_iff (fun _ => convert_iff)
        fun _ _ => ⟨Option.some.inj,congrArg some⟩

def prepend (first : Text) (out : Outcome S Text) :=
  out.map fun last => first ++ last

def expand (ops : Ops S) (s : Text) (m : Material) (g : Option ObjectId) :
    Nat → Text → Heap S → Option (Outcome S Text)
  | _,[],h => some (.normal [],h)
  | 0,_ :: _,_ => none
  | fuel+1,c :: tail,h =>
    let (piece,rest) := pick s m g c tail
    after (evaluate ops h piece) fun first u =>
      (expand ops s m g fuel rest u).map (prepend first)

inductive Expands (ops : Ops S) (s : Text) (m : Material) (g : Option ObjectId) :
    Text → Heap S → Outcome S Text → Prop where
  | done : Expands ops s m g [] base (.normal [],base)
  | bad : pick s m g c tail = (ref,rest) → Evaluated ops base ref (.typeError,u) →
      Expands ops s m g (c :: tail) base (.typeError,u)
  | thrown : pick s m g c tail = (ref,rest) → Evaluated ops base ref (.throwValue e,u) →
      Expands ops s m g (c :: tail) base (.throwValue e,u)
  | step : pick s m g c tail = (ref,rest) → Evaluated ops base ref (.normal value,u) →
      Expands ops s m g rest u out →
      Expands ops s m g (c :: tail) base (prepend value out)

theorem expanded (ok : expand ops s m g fuel template h = some out) :
    Expands ops s m g template h out := by
  induction fuel generalizing template h out with
  | zero =>
    cases template with
    | nil => cases ok;exact .done
    | cons => cases ok
  | succ n ih =>
    cases template with
    | nil => cases ok;exact .done
    | cons c tail =>
      rw [expand] at ok
      cases which : pick s m g c tail with
      | mk ref rest =>
        rw [which] at ok
        obtain ⟨⟨code,u⟩,got,done⟩ := Assign.bind_some_iff.mp ok
        have read := evaluate_iff.mp got
        cases code with
        | typeError => cases done;exact .bad which read
        | throwValue => cases done;exact .thrown which read
        | normal value =>
          obtain ⟨last,run,rfl⟩ := Assign.map_some done
          exact .step which read (ih run)

theorem enough (done : Expands ops s m g template h out)
    (room : template.length ≤ n) : expand ops s m g n template h = some out := by
  induction done generalizing n with
  | done => cases n <;> rfl
  | bad picked read | thrown picked read =>
    cases n with
    | zero => cases room
    | succ n =>
      rw [expand,picked]
      dsimp only
      rw [evaluate_iff.mpr read]
      rfl
  | @step c tail ref rest base value u out picked read _ ih =>
    cases n with
    | zero => cases room
    | succ n =>
      have shorter := consumes s m g c tail
      rw [picked] at shorter
      have size : rest.length ≤ n := Nat.le_trans shorter (Nat.le_of_succ_le_succ room)
      rw [expand,picked]
      dsimp only
      rw [evaluate_iff.mpr read]
      change (expand ops s m g n rest u).map (prepend value) = _
      rw [ih size]
      rfl

def substitute (ops : Ops S) (s : Text) (m : Material) (g : Option ObjectId)
    (template : Text) (h : Heap S) := expand ops s m g template.length template h

theorem substitute_iff : substitute ops s m g template h = some out ↔
    Expands ops s m g template h out :=
  ⟨fun ok => expanded ok,fun done => enough done (Nat.le_refl _)⟩

end JsProof.Objects.RegExpReplace
