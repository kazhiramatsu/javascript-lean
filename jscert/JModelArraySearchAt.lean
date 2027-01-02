import JModelArraySearchReads
import FlowTypedRelativeAt
import Test262ArrayAt

/-!
Array.prototype.at converts the offset even when the captured length
is zero. Each normal or abrupt conversion preserves its own heap.
Successful array creation and the optional valueOf counter observation
are checked at the ends of the series.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SearchAt
open Test262 Test262.ArrayAt
open Objects.Outcome (Follows Then)
open IteratorCells (Memory literal)
open IteratorCells.Id (source arrayProto expected global)
open Objects.Assign (lengthKey)
open GeneratorMeta (num)
variable {h t : Memory} {hook : Option Hook} {c : ArrayAt.Check}

theorem transfer {A B : Type} {step : Option (Objects.Outcome IteratorCells.State A)}
    {fact : Objects.Outcome IteratorCells.State A → Prop}
    {next more : A → Memory → Objects.Outcome IteratorCells.State B → Prop}
    {out : Objects.Outcome IteratorCells.State B}
    (event : ∀ {a}, step = some a → fact a)
    (cont : ∀ {x u r}, next x u r → more x u r)
    (run : Then step next out) : Follows fact more out := by
  cases run with
  | typeError hit => exact .typeError (event hit)
  | thrown hit => exact .thrown (event hit)
  | normal hit tail => exact .normal (event hit) (cont tail)

def Converted (hook : Option Hook) (h : Memory) (v : Objects.Value)
    (r : Objects.Outcome IteratorCells.State Objects.ArraySearch.Offset) :=
  ∃ z, Objects.Strings.Coerced (numbers hook) h v .number (numbers hook).codec.asNumber z ∧
    z.map Objects.ArraySearch.truncate = r

def Detail (hook : Option Hook) (h : Memory) (arg : Objects.Value) :=
  Follows (Objects.Get IteratorCells.invoke h source lengthKey (.object source) h.nodes.length)
    fun raw v => Follows (Converted hook v raw) fun len w =>
      Follows (Converted hook w arg) fun x t =>
        Objects.ArrayRange.At.Read (ops hook) t source (Objects.ArraySearch.toLength len) x

theorem detail {arg out} (run : Objects.ArrayRange.At.Reached (ops hook) h (.object source) arg out) :
    Detail hook h arg out := by
  cases run with
  | typeError hit | thrown hit => cases hit
  | normal box read =>
    cases box
    refine transfer (fun hit => Objects.get_iff.mpr hit) ?_ read
    intro raw v r size
    refine transfer (fun hit => via_coercion (hook := hook) (h := v) (v := raw) hit) ?_ size
    intro len w s offset
    exact transfer (fun hit => via_coercion (hook := hook) (h := w) (v := arg) hit)
      (fun last => last) offset

def Reached (hook : Option Hook) (h : Memory) (receiver arg : Objects.Value)
    (out : Objects.Completion Objects.Value) (z : Memory) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start
    (Flow.RelativeAt.ordinary (ArrayMethods.search (ops hook)) receiver arg) h)
    (Flow.VM.start (.done out) z)

theorem reached_iff {receiver arg out} :
    Reached hook h receiver arg out t ↔ Objects.ArrayRange.At.Reached (ops hook) h receiver arg (out,t) :=
  Flow.RelativeAt.ordinary_trace (ArrayMethods.search_ok _)

def Checked (hook : Option Hook) (h : Memory) (c : ArrayAt.Check) (z : Memory) :=
  ArrayThis.checkedField h source atKey (.object ArrayThis.methodId) = true ∧
  Objects.Get IteratorCells.invoke h source atKey (.object source) h.nodes.length
    (.normal (.object ArrayThis.methodId),h) ∧
  Reached hook h (.object source) c.argument.raw c.answer z ∧
  Detail hook h c.argument.raw (c.answer,z)

theorem checked_iff : Checked hook h c t ↔ Observed hook h c t := by
  constructor
  · rintro ⟨known,_,ready,_⟩
    exact ⟨known,reached_iff.mp ready⟩
  · rintro ⟨known,step⟩
    exact ⟨known,ArrayThis.checked_get known,reached_iff.mpr step,detail step⟩

def Seen (p : ArrayAt.Program) (z : Memory) : Prop :=
  match p.body with
  | .calls setup items tests count =>
    let h := ArrayAt.start items setup
    ready h p.kind = true ∧ items.length ≤ Objects.Arrays.maxLength ∧
      h.node source = some (literal items) ∧
      Objects.Arrays.literal (some arrayProto) (items.map fun v => v.map Objects.Value.primitive) =
        some (literal items) ∧ h.node expected = some (literal []) ∧
      Series.Path (Checked setup) h tests z ∧ observed z count = true ∧
      ∀ n, count = some n → Objects.Get IteratorCells.invoke z global countKey (.object global)
        z.nodes.length (.normal (num n),z)
  | .borrowed receivers =>
    let h := ArrayAt.start [] none
    ready h p.kind = true ∧ (∀ d, d ∈ receivers →
      (d = .undef ∨ d = .null) ∧ Reached none h (.primitive d) .undef .typeError h) ∧ z = h

theorem seen_iff {p} : Seen p t ↔ Complete p t := by
  unfold Seen Complete
  cases p.body with
  | borrowed =>
    exact and_congr_right fun _ => and_congr
      (forall_congr' fun _ => forall_congr' fun _ => and_congr_right fun _ => reached_iff) Iff.rfl
  | calls setup items tests count =>
    constructor
    · rintro ⟨ready,small,_,_,_,steps,done,_⟩
      exact ⟨ready,small,(SearchIncludes.sequence_iff checked_iff).mpr steps,done⟩
    · rintro ⟨ready,small,steps,done⟩
      obtain ⟨src,made,other⟩ := created items setup small
      refine ⟨ready,small,src,made,other,(SearchIncludes.sequence_iff checked_iff).mp steps,done,?_⟩
      rintro n rfl
      exact ArrayThis.checked_get done

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode : Bool} {src : String} :
    Pass mode src ↔ Accepted sys s lexAll parse mode src (fun p => ∃ t, Seen p t) :=
  Series.file fun _ => exists_congr fun _ => seen_iff.symm

end JsProof.JSCert.Registered.SearchAt
