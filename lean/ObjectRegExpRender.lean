import ObjectRegExpReplacement

/-! ECMA-262 (2025) §22.2.6.11 steps 13–17. Compute the replacement
even when a user-supplied index moves backwards. In that case only
the text append is skipped. Getter and callback effects persist.
All gaps and the trailing suffix come from the original string. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpReplace
open Values (Text)
open RegExpExec (Ops)
open Outcome (after Follows)

structure Current where
  offset : Nat := 0
  output : Text := []

def Current.insert (a : Current) (s : Text) (m : Material) (value : Text) : Current :=
  if a.offset ≤ m.position then
    ⟨m.position + m.matched.length,a.output ++
      Strings.Replacement.gap s a.offset m.position ++ value⟩
  else a

def Current.result (a : Current) (s : Text) := a.output ++ s.drop a.offset

variable {S : Type} {ops : Ops S} {s : Text} {box : Boxer S} {m : Material} {h : Heap S}
  {i : ObjectId} {a : Current} {mode : Mode} {budget : Nat}

theorem backward_position (lt : m.position < a.offset) (s value : Text) :
    a.insert s m value = a :=
  ite_eq_right (Nat.not_le_of_lt lt)

theorem past_end (le : s.length ≤ a.offset) : a.result s = a.output := by
  rw [Current.result,List.drop_eq_nil_of_le le,List.append_nil]

theorem moves_forward (a : Current) (s : Text) (m : Material) (value : Text) :
    a.offset ≤ (a.insert s m value).offset := by
  unfold Current.insert
  split
  next fits => exact Nat.le_trans fits (Nat.le_add_right ..)
  next => exact Nat.le_refl _

def paint (ops : Ops S) (box : Boxer S) (budget : Nat) (mode : Mode) (s : Text)
    (i : ObjectId) (a : Current) (h : Heap S) : Option (Outcome S Current) :=
  after (extract ops budget s.length i h) fun material u =>
    after (replacement ops box s material u mode) fun value t =>
      some (.normal (a.insert s material value),t)

def Painted (ops : Ops S) (box : Boxer S) (budget : Nat) (mode : Mode) (s : Text)
    (i : ObjectId) (a : Current) (h : Heap S) :=
  Follows (Extracted ops budget s.length i h) fun material u =>
    Follows (Replaced ops box s material u mode) fun value t out =>
      (Completion.normal (a.insert s material value),t) = out

theorem paint_iff : paint ops box budget mode s i a h = some out ↔
    Painted ops box budget mode s i a h out :=
  Outcome.after_iff (fun _ => extract_iff) fun _ _ =>
    Outcome.after_iff (fun _ => replacement_iff) fun _ _ => ⟨Option.some.inj,congrArg some⟩

theorem backward_effect (read : Extracted ops budget s.length i h (.normal m,u))
    (called : Replaced ops box s m u mode (.normal value,t))
    (lt : m.position < a.offset) :
    paint ops box budget mode s i a h = some (.normal a,t) :=
  paint_iff.mpr (.normal read (.normal called (by rw [backward_position lt])))

theorem backward_throw (read : Extracted ops budget s.length i h (.normal m,u))
    (called : Replaced ops box s m u mode (.throwValue e,t)) (a : Current) :
    paint ops box budget mode s i a h = some (.throwValue e,t) :=
  paint_iff.mpr (.normal read (.thrown called))

def renderAll (ops : Ops S) (box : Boxer S) (budget : Nat) (mode : Mode) (s : Text) :
    Results → Current → Heap S → Option (Outcome S Text)
  | [],a,h => some (.normal (a.result s),h)
  | i :: rest,a,h =>
    after (paint ops box budget mode s i a h) (renderAll ops box budget mode s rest)

def Rendered (ops : Ops S) (box : Boxer S) (budget : Nat) (mode : Mode) (s : Text) :
    Results → Current → Heap S → Outcome S Text → Prop
  | [],a,h,out => (Completion.normal (a.result s),h) = out
  | i :: rest,a,h,out =>
    Follows (Painted ops box budget mode s i a h) (Rendered ops box budget mode s rest) out

theorem renderAll_iff : renderAll ops box budget mode s results a h = some out ↔
    Rendered ops box budget mode s results a h out := by
  induction results generalizing a h with
  | nil => exact ⟨Option.some.inj,congrArg some⟩
  | cons i rest ih =>
    rw [renderAll,Rendered]
    exact Outcome.after_iff (fun _ => paint_iff) fun _ _ => ih

def render (ops : Ops S) (box : Boxer S) (budget : Nat) : Renderer S :=
  fun mode s i rest => renderAll ops box budget mode s (i :: rest) {}

theorem render_iff : render ops box budget mode s i rest h = some out ↔
    Rendered ops box budget mode s (i :: rest) {} h out := renderAll_iff

theorem whole (executed : Finished (render ops box budget) mode s results h
    (.normal v,t)) :
    ∃ text, v = .primitive (.text text) ∧
      Rendered ops box budget mode s results {} h (.normal text,t) := by
  cases results with
  | nil => cases executed;exact ⟨s,rfl,rfl⟩
  | cons i rest =>
    rw [Finished] at executed
    cases executed with
    | normal run eq =>
      cases eq
      exact ⟨_,rfl,render_iff.mp run⟩

theorem success {lib : RegExpMatches.Ops S}
    (done : Executed lib (render lib.exec box budget) h receiver arg repl (.normal v,t)) :
    ∃ id s u mode w value x flags y results z text,
      receiver = .object id ∧
      Strings.Coerced lib.exec.strings h arg .string lib.exec.strings.codec.asText (.normal s,u) ∧
      Prepared lib u repl (.normal mode,w) ∧
      RegExpFlags.Accessed lib.exec.getter lib.flagsGetter lib.exec.fuel w id
        Strings.Protocol.flags (.normal value,x) ∧
      Strings.Coerced lib.exec.strings x value .string lib.exec.strings.codec.asText
        (.normal flags,y) ∧
      Scanned lib.exec (RegExpMatches.request id s flags) (lib.budget s) y (.normal results,z) ∧
      Rendered lib.exec box budget mode s results {} z (.normal text,t) ∧
      v = .primitive (.text text) := by
  cases receiver with
  | primitive | symbol => cases done
  | object id =>
    cases done with
    | normal arg more =>
      cases more with
      | normal mode more =>
        cases more with
        | normal value more =>
          cases more with
          | normal flags more =>
            cases more with
            | normal scan done =>
              obtain ⟨text,eq,painted⟩ := whole done
              exact ⟨id,_,_,_,_,_,_,_,_,_,_,text,rfl,arg,mode,value,flags,scan,painted,eq⟩

end JsProof.Objects.RegExpReplace
