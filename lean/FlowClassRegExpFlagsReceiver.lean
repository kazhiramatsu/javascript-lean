import FlowClassRegExpFlagsCapture

/-! Allocate the receiver first. For each accessor allocate a function,
    install its descriptor and register its action before visiting the
    next key. A duplicate key blocks before allocating another getter. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlags.AggregateFlow
open Objects
open Values (Text Datum)
open RegExpFlags (Flag)
open Flow.Linear (machine sequence emit fetch insist expectTrue effect_of_implements Confirms)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open StringFlags (accessor prototype)
open PrimitiveHome (key)
open Flow.OrdinaryAccess (get_iff)
open Flow.Linear renaming effect → eval

def install (i : ObjectId) (o : Object) (f : Flag) (a : Action) : Act Unit :=
  (issue {}).bind fun fn => .read fun h =>
    .write (h.setNode i (o.put f.key (.accessor (some fn) none true true))) <| .read fun t =>
      .write {t with extra.hooks := (fn,a) :: t.extra.hooks} (.done ())

theorem install_effect (i o f a h) : eval (install i o f a) h = some ((),add h i o f a) := rfl

def populate (i : ObjectId) : Entries → Act Unit
  | [] => .done ()
  | (f,a) :: rest => .read fun h =>
    fetch (h.node i) fun o =>
      if o.own f.key = none then (install i o f a).bind fun _ => populate i rest
      else .blocked "duplicate flag key"

theorem populate_effect (i xs h) : eval (populate i xs) h = (fields i xs h).map receipt := by
  induction xs generalizing h with
  | nil => rfl
  | cons pair xs ih =>
    rcases pair with ⟨f,a⟩
    rw [populate,eval,fields]
    apply Flow.Linear.Gate.found
    intro o
    by_cases yes : o.own f.key = none
    · rw [ite_eq_left yes,ite_eq_left yes,sequence,install_effect]
      exact ih _
    rw [ite_eq_right yes,ite_eq_right yes]
    rfl

theorem fields_iff {i xs h t} : fields i xs h = some t ↔ Built i xs h t := by
  refine ⟨built,?_⟩
  intro hit
  induction hit with
  | nil => rfl
  | cons node own _ ih =>
    rw [fields,node]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ite_eq_left own]
    exact ih

def receiver : Expr → Act V
  | .datum d => .done (.primitive d)
  | .symbol => emit fun h => (.symbol (13+h.extra.issued),{h with extra.issued := h.extra.issued+1})
  | .array => fetch (Arrays.literal (some 1) []) fun o =>
      (issue o).bind fun i => .done (.object i)
  | .ordinary xs =>
      (issue (StringScripts.proto 0)).bind fun i =>
      (populate i xs).bind fun _ => .done (.object i)
  | .prototype => .done (.object prototype)
  | .bound => .read fun h => fetch h.extra.receiver fun i => .done (.object i)

theorem receiver_effect (x h) : eval (receiver x) h = expr h x := by
  cases x with
  | array =>
    rw [receiver,expr]
    apply Reads.visit
    intro o
    rfl
  | ordinary xs =>
    rw [receiver,sequence,issue,Flow.Linear.emit_effect,expr]
    generalize h.allocate (StringScripts.proto 0) = pair
    rcases pair with ⟨i,t⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,populate_effect]
    cases fields i xs t <;> rfl
  | bound =>
    rw [receiver,eval,expr]
    apply Reads.visit
    intro i
    rfl
  | _ => rfl

theorem evaluated_iff {h x v t} : expr h x = some (v,t) ↔ Evaluated h x v t := by
  refine ⟨evaluated,?_⟩
  intro hit
  cases hit with
  | array made alloc _ =>
    rw [expr,made]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [alloc]
    rfl
  | ordinary alloc _ done =>
    rw [expr,alloc]
    dsimp only
    rw [fields_iff.mpr done]
    rfl
  | bound eq => rw [expr,eq]; rfl
  | _ => rfl

end JsProof.Test262.RegexpFlags.AggregateFlow
