import Test262ClassStaticOrder
import Test262ClassOverrideShadow

/-!
Ordinary class Get uses getter closures registered at class definition.
A setter-only accessor yields undefined through Read.missing. typeof
only accepts object identities registered as functions in this scope.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassStatic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Properties (Fields Applies)

def register (h : World) : Init → World
  | none => h
  | some (name,v) => put h name v

def StateAfter.find (s : StateAfter) (id : ObjectId) :=
  s.functions.find? (fun entry => entry.id == id)

def call (s : StateAfter) : Objects.Calls State := fun fn self args h =>
  match s.find fn with
  | some ⟨_,.getter,.conditional value msg⟩ =>
    if decide (ObjectBox.lookup h "isDefined" = some (flag true)) then
      (.normal (.primitive (.text value)),h)
    else ClassOverride.poison msg fn self args h
  | some ⟨_,.getter,.throws msg⟩ => ClassOverride.poison msg fn self args h
  | some ⟨_,.getter,.empty⟩ => (.normal .undef,h)
  | _ => (.throwValue .undef,h)

def access (s : StateAfter) (id : ObjectId) (field : Text) :=
  get (call s) s.heap id (.string field) (.object id) s.heap.nodes.length

def Access (s : StateAfter) (id : ObjectId) (field : Text) (v : V) (t : World) :=
  Get (call s) s.heap id (.string field) (.object id) s.heap.nodes.length (.normal v,t)

def observe (s : StateAfter) (id : ObjectId) : Observation → Option World
  | .order xs => compare s.heap id xs
  | .read field expected => do
    let (.normal v,t) ← access s id field | none
    guard (decide (v = expected))
    return t
  | .typeof field result => do
    let (.normal (.object fn),t) ← access s id field | none
    let _ ← s.find fn
    guard (decide (str "function" = .primitive (.text result)))
    return t

def Observed (s : StateAfter) (id : ObjectId) : Observation → World → Prop
  | .order xs,t => Compared s.heap id xs t
  | .read field expected,t => Access s id field expected t
  | .typeof field result,t =>
    ∃ fn entry, Access s id field (.object fn) t ∧ s.find fn = some entry ∧
      str "function" = .primitive (.text result)

variable {s t : StateAfter} {id : ObjectId} {w : World} {q : Observation}

theorem observe_iff : observe s id q = some w ↔ Observed s id q w := by
  cases q with
  | order xs => exact compare_iff
  | read field expected =>
    constructor
    · intro ok
      obtain ⟨⟨tag,_⟩,read,ok⟩ := unpack ok
      cases tag <;> try cases ok
      obtain ⟨_,same,done⟩ := unpack ok
      cases done
      rw [of_decide_eq_true (guarded same)] at read
      exact get_iff.mpr read
    · intro ok
      have read : Access s id field expected w := ok
      unfold Access at read
      refine repack (get_iff.mp read) ?_
      exact repack (by rw [decide_eq_true (Eq.refl _)];rfl) rfl
  | typeof field result =>
    constructor
    · intro ok
      obtain ⟨⟨tag,_⟩,read,ok⟩ := unpack ok
      cases tag with
      | normal val =>
        cases val <;> try cases ok
        obtain ⟨_,entry,ok⟩ := unpack ok
        obtain ⟨_,expected,done⟩ := unpack ok
        cases done
        exact ⟨_,_,get_iff.mpr read,entry,of_decide_eq_true (guarded expected)⟩
      | _ => cases ok
    · rintro ⟨_,_,read,entry,same⟩
      unfold Access at read
      exact repack (get_iff.mp read) (repack entry (repack (by rw [decide_eq_true same];rfl) rfl))

def install (id : ObjectId) (s : StateAfter) : List Element → Option StateAfter
  | [] => some s
  | e::es => do
    let (.normal (.object result),t) ← define s id e | none
    guard (decide (result = id))
    install id t es

inductive Installed (id : ObjectId) : StateAfter → List Element → StateAfter → Prop where
  | done {s : StateAfter} : Installed id s [] s
  | add {s t u : StateAfter} :
    Defines s id el (.normal (.object id)) t → Installed id t es u → Installed id s (el::es) u

theorem install_iff {es : List Element} : install id s es = some t ↔ Installed id s es t := by
  induction es generalizing s with
  | nil =>
    constructor
    · intro ok;cases ok;exact .done
    · intro ok;cases ok;rfl
  | cons el es ih =>
    constructor
    · intro ok
      obtain ⟨⟨tag,_⟩,ran,ok⟩ := unpack ok
      cases tag with
      | normal val =>
        cases val <;> try cases ok
        obtain ⟨_,identity,ok⟩ := unpack ok
        rw [of_decide_eq_true (guarded identity)] at ran
        exact .add (define_iff.mp ran) (ih.mp ok)
      | _ => cases ok
    · intro ok
      cases ok with
      | add first rest =>
        refine repack (define_iff.mpr first) ?_
        exact repack (by rw [decide_eq_true (Eq.refl id)];rfl) (ih.mpr rest)

theorem Installed.pure {es : List Element} (ok : Installed id s es t) :
    t.heap.extra = s.heap.extra := by
  induction ok with
  | done => rfl
  | add head _ ih => exact ih.trans head.pure
end JsProof.Test262.ClassStatic
