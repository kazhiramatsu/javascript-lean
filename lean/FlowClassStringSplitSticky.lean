import FlowClassStringSplitFields

/-! Compile the fresh sticky matcher used by split. A missed atom
    extends the pending field. A successful match skips a maximal run
    when requested, consumes one field and resets the pending text. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.SplitFields
open Objects.Strings
open Values (Text)
open Linear (effect sequence machine Code)
variable {S : Type}

def advance (a : Sticky.Atom) : Text → Code S Text
  | [] => .done []
  | c :: cs => .read fun _ =>
    if a.accepts c then advance a cs else .done (c :: cs)

theorem advance_effect (a s) (h : S) :
    effect (advance a s) h = some (s.dropWhile a.accepts,h) := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
    rw [advance,effect,List.dropWhile_cons]
    cases a.accepts c
    · rfl
    exact ih

def skip (r : Sticky.Rule) (s : Text) : Code S Text :=
  if r.many then advance r.atom s else .done s

theorem skip_effect (r s) (h : S) :
    effect (skip r s) h = some (Sticky.skip r s,h) := by
  rw [skip,Sticky.skip]
  cases r.many
  · rfl
  exact advance_effect ..

def scan (r : Sticky.Rule) (pending s : Text) (limit : Nat) : Nat → Code S (List Text)
  | 0 => .done (if limit = 0 then [] else [pending])
  | fuel+1 => .read fun _ => match limit,s with
    | 0,_ => .done []
    | _+1,[] => .done [pending]
    | n+1,c :: rest =>
      if r.atom.accepts c then
        (skip r rest).bind fun tail =>
          (scan r [] tail n fuel).bind fun out => .done (pending :: out)
      else scan r (pending ++ [c]) rest (n+1) fuel

theorem scan_effect (r pending s n fuel) (h : S) :
    effect (scan r pending s n fuel) h = some (Sticky.scan r pending s n fuel,h) := by
  induction fuel generalizing pending s n with
  | zero => rfl
  | succ fuel ih =>
    rcases n with _|n
    · rfl
    rcases s with _|⟨c,rest⟩
    · rfl
    dsimp only [scan,effect,Sticky.scan]
    cases r.atom.accepts c
    · exact ih ..
    rw [ite_eq_left rfl,ite_eq_left rfl,sequence,skip_effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,ih]
    rfl

def sticky (s : Text) (p : Sticky.Pattern) (n : Nat) : Code S (List Text) :=
  match p with
  | .empty => units s n
  | .rule r => scan r [] s n s.length

theorem sticky_effect (s p n) (h : S) :
    effect (sticky s p n) h = some (Sticky.split s p n,h) := by
  cases p
  · exact units_effect ..
  exact scan_effect ..

end JsProof.Flow.SplitFields
