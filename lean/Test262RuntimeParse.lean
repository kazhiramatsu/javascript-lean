import Test262RuntimeSyntax

/-!
The full statement list, including code after a throw, must be valid
before the global environment is consulted. Var hoisting is restricted
to the Script level. A block or the sole default clause of a switch
pushes a frame and pops it on exit. Only a literal discriminant can be
erased, since its evaluation has no effects and cannot fail.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Runtime

namespace Parse

def add (op : Op) (program : Program) : Option Program := do
  match op with
  | .declare b _ =>
    if hasBinding (fun other => decide (other.name = b.name)) program.globals then none
    else return ⟨b :: program.globals, op :: program.body⟩
  | _ => return { program with body := op :: program.body }

def localBody (raw : Bool) : Nat → Reader Program
  | 0, _ => none
  | _+1, ⟨.rc, _⟩ :: rest => some (⟨[], []⟩, rest)
  | fuel+1, ts => do
    let (op, more) ← statement true raw ts
    let (body, rest) ← localBody raw fuel more
    return (← add op body, rest)

private def scope (ts : Tokens) : Option Tokens :=
  match ts with
  | ⟨.lc, _⟩ :: rest => some rest
  | ⟨.word "switch", _⟩ :: ⟨.lp, _⟩ :: ⟨.number _, _⟩ :: ⟨.rp, _⟩ :: ⟨.lc, _⟩ ::
      ⟨.word "default", _⟩ :: ⟨.colon, _⟩ :: rest => some rest
  | _ => none

def script (raw : Bool) : Nat → Tokens → Option Program
  | 0, _ => none
  | _+1, [] => some ⟨[], []⟩
  | fuel+1, ts => do
    match scope ts with
    | some inner =>
      let (body, rest) ← localBody raw fuel inner
      let more ← script raw fuel rest
      return ⟨more.globals, .enter body.globals :: (body.body ++ .leave :: more.body)⟩
    | none =>
      let (op, rest) ← statement false raw ts
      add op (← script raw fuel rest)

private theorem seen {bs : List Binding} {x : String} (h : x ∈ bs.map Binding.name) :
    hasBinding (fun other => decide (other.name = x)) bs = true := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    rw [List.map_cons] at h
    cases h with
    | head => simp [hasBinding]
    | tail _ mem => simp [hasBinding, ih mem]

theorem add_unique {op next p} (h : add op next = some p)
    (unique : (next.globals.map Binding.name).Nodup) :
    (p.globals.map Binding.name).Nodup := by
  cases op with
  | declare b v =>
    cases existsName : hasBinding (fun other => decide (other.name = b.name)) next.globals with
    | true => simp [add, existsName] at h
    | false =>
      simp [add, existsName] at h
      subst p
      exact List.nodup_cons.mpr ⟨fun mem => Bool.false_ne_true (existsName.symm.trans (seen mem)), unique⟩
  | _ => simp [add] at h; subst p; exact unique

theorem script_unique {raw fuel ts p} (h : script raw fuel ts = some p) :
    (p.globals.map Binding.name).Nodup := by
  induction fuel generalizing ts p with
  | zero => cases h
  | succ fuel ih =>
    cases ts with
    | nil => cases h; exact .nil
    | cons t ts =>
      unfold script at h
      cases s : scope (t :: ts) with
      | some inner =>
        cases step : localBody raw fuel inner with
        | none => simp [s, step] at h
        | some pair =>
          obtain ⟨body, rest⟩ := pair
          cases tail : script raw fuel rest with
          | none => simp [s, step, tail] at h
          | some more =>
            simp [s, step, tail] at h
            subst p
            exact ih (p := more) tail
      | none =>
        cases step : statement false raw (t :: ts) with
        | none => simp [s, step] at h
        | some pair =>
          obtain ⟨op, rest⟩ := pair
          cases tail : script raw fuel rest with
          | none => simp [s, step, tail] at h
          | some more =>
            simp [s, step, tail] at h
            exact add_unique h (ih tail)

end Parse

def parse (raw : Bool) (ts : Tokens) : Option Program :=
  Parse.script raw (ts.length + 1) ts

theorem parse_unique {raw ts p} (h : parse raw ts = some p) :
    (p.globals.map Binding.name).Nodup := Parse.script_unique h

end JsProof.Test262.Runtime
