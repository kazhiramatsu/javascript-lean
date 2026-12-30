import Test262IntlResolvedSingle
import Test262IntlProbeRecordChange
import Test262Reflexivity

/-!
Two consecutive resolvedOptions calls followed by an own
property probe on the earlier result. Verify the third and fourth
constructors independently, including ignored properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlProbeRecord
open Values Objects


open Intl.Options (field ascii)
open Intl.Options.Record (Bag Results collect result display resolved resolve Initialized initialized)
private def text := Intl.Options.Record.string
open IntlResolved (made start Receiver receiver active store)

inductive BagKind where | ordinary | lookup | extra

def language : Bag := [("type",text (ascii "language"))]

def options : BagKind → Bag
  | .ordinary => language
  | .lookup => ("localeMatcher",text (ascii "lookup"))::language
  | .extra => [("chaos",text (ascii "yes")),("random",text (ascii "sure")),
    ("0",ArrayCallback.indexValue 42)] ++ language

def fields : Results :=
  [("style",ascii "long"),("type",ascii "language"),("fallback",ascii "code"),
   ("languageDisplay",ascii "dialect")]

def slotValues (b : BagKind) : Results :=
  ("localeMatcher",ascii (match b with | .lookup => "lookup" | _ => "best fit"))::fields

def propertyNames := [field "locale",field "style",field "type",field "fallback",field "languageDisplay"]
def record (locale : Text) := result locale fields

structure Resolved (b : BagKind) (locale : Text) (h : Classes.Store) : Prop where
  prepared : Initialized .display (options b) (slotValues b)
  call : resolve active (store (slotValues b)) (.object made.1) locale h =
    some (.normal h.nodes.length,(h.allocate (record locale)).2)
  fresh : h.node h.nodes.length = none
  exactRecord : (h.allocate (record locale)).2.node h.nodes.length = some (record locale)
  ordinary : (record locale).prototype = some 0
  keys : (record locale).ownKeys = propertyNames
  excluded : (record locale).own (field "localeMatcher") = none

theorem one (b : BagKind) (locale : Text) (h : Classes.Store) : Resolved b locale h := by
  have entered : active made.1 Intl.Service.display.name = true :=
    Intl.initialized_here (fun _ _ => false) made.1 .display
  have ready : store (slotValues b) made.1 = some (slotValues b) := by rw [store,ite_eq_left rfl]
  have shape : display (slotValues b) = some fields := by cases b <;> kernel_rfl
  obtain ⟨run,fresh,node,parent⟩ := resolved h locale entered ready shape
  refine ⟨initialized ?_,run,fresh,node,parent,rfl,rfl⟩
  cases b <;> kernel_rfl

def nextStore (t : Text) := (start.allocate (record t)).2

structure DisplayChecked (locale : Text) : Prop where
  site : Receiver
  first : Resolved .ordinary locale start
  second : Resolved .ordinary locale (nextStore locale)
  different : start.nodes.length ≠ (nextStore locale).nodes.length
  property : ∃ t, IntlResolved.Tested start.nodes.length
    ((nextStore locale).allocate (record locale)).2 [(ascii "locale",text (ascii "en-US"))] t
  lookup : ∀ r, Resolved .lookup r start
  extra : ∀ r, Resolved .extra r start

theorem displayChecked (locale : Text) (exactChoice : locale = ascii "en-US") : DisplayChecked locale := by
  subst locale
  let tag := ascii "en-US"
  have own : (record tag).own (.string (ascii "locale")) = some (.fresh (text tag)) := rfl
  have first := one .ordinary tag start
  have second := one .ordinary tag (nextStore tag)
  have keep : (nextStore tag).node start.nodes.length = some (record tag) := first.exactRecord
  have ok : ProbeOK (text tag) DataProbe.trial := ⟨rfl,by decide⟩
  obtain ⟨t,h,_⟩ := single (Heap.allocate_preserves keep (record tag)) own ok
  refine ⟨receiver,first,second,?_,⟨t,h⟩,fun _ => one ..,fun _ => one ..⟩
  intro eq
  rw [eq,second.fresh] at keep
  cases keep

end JsProof.Test262.IntlProbeRecord
