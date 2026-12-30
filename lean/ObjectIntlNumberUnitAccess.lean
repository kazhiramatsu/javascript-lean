import ObjectIntlNumberUnitDecision

/-!
Ordered ordinary option Gets on the observable style, currency and unit projection. Reordering own literal fields is observationally irrelevant for these direct reads. Explicit undefined retains a descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumberUnit
open Values (Text)
open Options (ascii field)
open Options.Record (Bag initial fetched)
open Locales (text)
abbrev Store := Heap Unit

def Style.slot : Style → Option Value
  | .omitted => none
  | .undef => some .undef
  | s => some (text (ascii s.name))

def option (k : String) (value : Option Value) : Bag :=
  match value with
  | none => []
  | some v => [(k,v)]

def build (style cash unit : Option Value) : Bag :=
  option "style" style ++ option "currency" cash ++ option "unit" unit

def bag (x : Input) := build x.style.slot (x.cash.map text) (x.measure.map text)

def attrs (style cash unit : Option Value) : List (String × Option Value) :=
  [("style",style),("currency",cash),("currencyDisplay",none),("currencySign",none),
    ("unit",unit),("unitDisplay",none)]

def observed (x : Input) := attrs x.style.slot (x.cash.map text) (x.measure.map text)

theorem comparisons (s c u : Option Value) :
    (attrs s c u).map (fun i => Options.Record.lookup (field i.1) (build s c u)) =
      (attrs s c u).map Prod.snd := by
  cases s <;> cases c <;> cases u <;> rfl

theorem element {α β : Type} {f g : α → β} {xs : List α}
    (eq : xs.map f = xs.map g) (x : α) (mem : x ∈ xs) : f x = g x := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    rw [List.map_cons,List.map_cons] at eq
    rcases List.mem_cons.mp mem with rfl|later
    · exact (List.cons.inj eq).1
    · exact ih (List.cons.inj eq).2 later

theorem same {x : Input} {k v} (mem : (k,v) ∈ observed x) :
    Options.Record.lookup (field k) (bag x) = v :=
  element (comparisons ..) _ mem

inductive Sample (b : Bag) (call : Calls Unit) : List (String × Option Value) → Prop where
  | done : Sample b call []
  | read : (Options.Record.table b).own (field k) = slot.map Descriptor.fresh →
      Get call (initial b) 1 (field k) (.object 1) 2 (.normal (slot.getD .undef),initial b) →
      Sample b call tail → Sample b call ((k,slot)::tail)

theorem sample {x : Input} {ks : List (String × Option Value)}
    (bound : ∀ e ∈ ks, e ∈ observed x) (call : Calls Unit) : Sample (bag x) call ks := by
  induction ks with
  | nil => exact .done
  | cons p tail ih =>
    obtain ⟨k,v⟩ := p
    have eq := same (bound (k,v) (.head _))
    have yes := fetched (bag x) k call
    rw [Options.Record.read,eq] at yes
    exact .read (by rw [Options.Record.own,eq]) yes (ih (fun _ mem => bound _ (.tail _ mem)))

def trace (x : Input) (r : Verdict) :=
  (observed x).take r.reads.length

theorem ordered (x : Input) (r : Verdict) :
    (trace x r).map Prod.fst = r.reads ∧ ∀ call, Sample (bag x) call (trace x r) :=
  ⟨by cases r <;> rfl,fun call => sample (fun _ mem => List.mem_of_mem_take mem) call⟩

def eligible (x : Input) := x.cash.all Strings.allowed && x.measure.all Strings.allowed
def Coerces (v : Option Text) :=
  ∀ s, v = some s → ∀ h : Store, Strings.Coerced Options.Range.ops h (text s) .string
    Options.Range.codec.asText (.normal s,h)

theorem stringified {v : Option Text} (ok : v.all Strings.allowed = true) : Coerces v := by
  intro s assigned h
  rw [assigned] at ok
  have good : Strings.allowed s = true := ok
  apply Options.Range.direct
  change (if Strings.allowed s then some (Completion.normal s) else none) = _
  rw [good]
  rfl

structure Checked (x : Input) (r : Verdict) : Prop where
  code : Coerces x.cash
  unit : Coerces x.measure
  order : (trace x r).map Prod.fst = r.reads
  actual : ∀ call, Sample (bag x) call (trace x r)
  decision : Decision x r
  observe : r = .ready → Projected x

theorem checked {x r} (ok : eligible x = true) (out : run x = r) : Checked x r := by
  subst r
  rw [eligible,Bool.and_eq_true] at ok
  exact ⟨stringified ok.1,stringified ok.2,(ordered _ _).1,(ordered _ _).2,decided _,projected⟩

end JsProof.Objects.Intl.NumberUnit
