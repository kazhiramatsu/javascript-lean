import Test262RegExpSplitExec

/-! The setter receives the strict trial cursor. The optional first
store is visible to the getter and the next exec call. A log appends
the same number converted to decimal and the parsed delimiter. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitDynamic
open Objects
open Values (Text)
open RegExpClosures (localVar write read_back frame Reply)
open StringScripts (World raiseError)

inductive Setter where
  | store (save : Option String) (log : Option (String × Text))
  | raise
  deriving Lean.ToExpr

inductive Getter where
  | read (e : Expr)
  | raise
  deriving Lean.ToExpr

def save (h : World) (v : Objects.Value) : Option String → World
  | none => h
  | some name => write h name v

def trace (h : World) (v : Objects.Value) : Option (String × Text) → Option World
  | none => some h
  | some (name,tail) => do
    let .primitive (.text old) ← localVar h name | none
    let .primitive (.number n) := v | none
    let chars ← NumberText.render n
    return write h name (.primitive (.text (old ++ (chars ++ tail))))

inductive Traced (h : World) (v : Objects.Value) : Option (String × Text) → World → Prop where
  | silent : Traced h v none h
  | append : localVar h name = some (.primitive (.text old)) → v = .primitive (.number n) →
      NumberText.render n = some chars →
      t = write h name (.primitive (.text (old ++ (chars ++ tail)))) →
      localVar t name = some (.primitive (.text (old ++ (chars ++ tail)))) →
      Traced h v (some (name,tail)) t

theorem traced (ok : trace h v log = some t) : Traced h v log t := by
  cases log with
  | none => cases ok;exact .silent
  | some p =>
    obtain ⟨name,tail⟩ := p
    rw [trace] at ok
    obtain ⟨r,found,left⟩ := Assign.bind_some_iff.mp ok
    split at left
    next =>
      split at left
      next =>
        obtain ⟨chars,render,done⟩ := Assign.bind_some_iff.mp left
        cases done
        exact .append found rfl render rfl (read_back _ _ _)
      next => cases left
    next => cases left

def setter (h : World) (v : Objects.Value) : Setter → Option Reply
  | .raise => some (raiseError h)
  | .store name log => do return (.normal .undef,← trace (save h v name) v log)

inductive DidSet (h : World) (v : Objects.Value) : Setter → Reply → Prop where
  | raise : DidSet h v .raise (raiseError h)
  | store : Traced (save h v name) v log t → DidSet h v (.store name log) (.normal .undef,t)

theorem did_set (ok : setter h v s = some out) : DidSet h v s out := by
  cases s with
  | raise => cases ok;exact .raise
  | store =>
    rw [setter] at ok
    obtain ⟨t,wrote,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .store (traced wrote)

theorem saved (ok : setter h v (.store (some name) (some (log,tail))) = some (.normal .undef,t))
    (distinct : log ≠ name) : localVar t name = some v := by
  cases did_set ok with
  | store hit =>
    cases hit with
    | append _ _ _ eq _ =>
      subst t
      exact (frame _ log name _ distinct).trans (read_back _ _ _)

def getter (h : World) : Getter → Option Reply
  | .raise => some (raiseError h)
  | .read e => finish h (.value e)

theorem got (hit : getter h (.read e) = some out) :
    ∃ v t, Evaluated h e v t ∧ out = (.normal v,t) := by
  cases finished (exit := .value e) hit with
  | value found => exact ⟨_,_,found,rfl⟩

end JsProof.Test262.RegExpSplitDynamic
