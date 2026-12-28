import ObjectRegExpArrayOrigin

/-! A successful array path for ordinary RegExp matches. On the
single-result branch require the actual initial exec function and a
matched internal slot. A custom exec can return a plain object and is
therefore excluded from this specialization. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpArrayResult
open Values (Text)
open RegExpMatches (request choose Chosen)
open RegExpExec (execKey)

structure Driver (S : Type) where
  native : RegExpUnit.Ops S
  slots : RegExpCore.Slots
  exec : ObjectId
  flagsGetter : ObjectId
  budget : Text → Nat

variable {S : Type} {d : Driver S} {h t : Heap S} {i j : ObjectId} {s f : Text}

def Driver.ops (d : Driver S) : RegExpMatches.Ops S where
  exec := RegExpCore.dispatch d.native d.slots d.exec
  flagsGetter := d.flagsGetter
  arrayPrototype := d.native.arrayPrototype
  budget := d.budget

def single (d : Driver S) (i : ObjectId) (s : Text) (h : Heap S) :
    Option (ObjectId × Heap S) := do
  let (.normal (.object fn),u) ← RegExpExec.get d.ops.exec h i execKey | none
  if fn = d.exec then
    let p ← d.slots i
    let (.normal (some j),t) ← RegExpCore.run d.native p u i s | none
    return (j,t)
  else none

def branch (d : Driver S) (i : ObjectId) (s f : Text) (h : Heap S) :
    Option (ObjectId × Heap S) := do
  if (request i s f).global then
    let (.normal (.object j),t) ← choose d.ops i s f h | none
    return (j,t)
  else single d i s h

theorem single_hit (ok : single d i s h = some (j,t)) :
    RegExpExec.Executes d.ops.exec h i s (.normal (some j),t) ∧
      Origin d.native.arrayPrototype j t := by
  obtain ⟨⟨c,u⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | typeError | throwValue => cases rest
  | normal v =>
    cases v with
    | symbol | primitive => cases rest
    | object fn =>
      dsimp only at rest
      split at rest
      next eq =>
        subst fn
        obtain ⟨p,slot,hit⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨⟨code,w⟩,done,last⟩ := Assign.bind_some_iff.mp hit
        cases code with
        | typeError | throwValue => cases last
        | normal result =>
          cases result with
          | none => cases last
          | some matched =>
            cases last
            refine ⟨RegExpExec.run_iff.mp ?_, captured (RegExpCore.run_iff.mp done)⟩
            have actual := RegExpCore.dynamic (ops := d.native) (slots := d.slots) (fn := d.exec)
              (s := s) (RegExpExec.read_iff.mp read) slot
            exact actual.trans done
      next => cases rest

theorem branched (ok : branch d i s f h = some (j,t)) :
    Chosen d.ops i s f h (.normal (.object j),t) ∧ Origin d.native.arrayPrototype j t := by
  unfold branch at ok
  split at ok
  next yes =>
    obtain ⟨⟨code,u⟩,ran,done⟩ := Assign.bind_some_iff.mp ok
    cases code with
    | typeError | throwValue => cases done
    | normal result =>
      cases result with
      | primitive | symbol => cases done
      | object found =>
        cases done
        have hit := RegExpMatches.choose_iff.mp ran
        refine ⟨hit,?_⟩
        unfold Chosen at hit
        dsimp only at hit
        rw [ite_eq_left yes] at hit
        cases hit with
        | normal _ completed => exact collected completed
  next no =>
    obtain ⟨hit,made⟩ := single_hit ok
    refine ⟨?_,made⟩
    unfold Chosen
    dsimp only
    rw [ite_eq_right no]
    exact .normal hit rfl

def run (d : Driver S) (h : Heap S) (i : ObjectId) (arg : Value) :
    Option (ObjectId × Heap S) := do
  let (.normal subject,u) ← Strings.toText d.ops.exec.strings h arg | none
  let (.normal flags,v) ← RegExpFlags.access d.ops.exec.getter d.flagsGetter
    d.ops.exec.fuel u i Strings.Protocol.flags | none
  let (.normal codes,w) ← Strings.toText d.ops.exec.strings v flags | none
  branch d i subject codes w

theorem success (ok : run d h i arg = some (j,t)) :
    RegExpMatches.Executed d.ops h (.object i) arg (.normal (.object j),t) ∧
    Origin d.native.arrayPrototype j t := by
  obtain ⟨⟨c,u⟩,input,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | typeError | throwValue => cases rest
  | normal s =>
    obtain ⟨⟨k,v⟩,got,rest⟩ := Assign.bind_some_iff.mp rest
    cases k with
    | typeError | throwValue => cases rest
    | normal flags =>
      obtain ⟨⟨r,w⟩,rendered,done⟩ := Assign.bind_some_iff.mp rest
      cases r with
      | typeError | throwValue => cases done
      | normal f =>
        obtain ⟨hit,made⟩ := branched done
        exact ⟨.normal (Strings.coerce_iff.mp input)
          (.normal (RegExpFlags.access_iff.mp got) (.normal (Strings.coerce_iff.mp rendered) hit)),made⟩

end JsProof.Objects.RegExpArrayResult
