import ObjectIntlLocaleOriginalUpdate
import ObjectIntlLocaleOperand

/-!
Read resulting fields through Locale accessors. The diagnostic template
on the two-option path also converts the options object with string hint.
Its inherited toString sees an ordinary object with no @@toStringTag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleOriginal
open Values (Text)
open Options (ascii field)
open Locales (text)
open ConstructorRealm (instanceObject)
open Subclass (Memory)
open LanguageId (Entry)

def Result.atKey (x : Result) : LocaleOptions.Kind → Option Text
  | .language => some x.root.language
  | .script => x.root.script.map LanguageId.title
  | .region => x.root.region.map (List.map Canonical.upper)
  | .numbering => if x.key = ascii "nu" then some x.value else none
  | .calendar => if x.key = ascii "ca" then some x.value else none
  | _ => none

def accessor (k : LocaleOptions.Kind) :=
  Subclass.created (Subclass.basis k.name true).heap 2
def getter (x : Result) (k : LocaleOptions.Kind) : Calls Unit := fun id self args h =>
  if id = 4 ∧ args = [] ∧ initialized TagOrder.brand Service.locale.name self = true then
    (.normal ((x.atKey k).map text |>.getD .undef),h)
  else (.typeError,h)

def exactValue (x : Result) (i : Item) := decide (x.atKey i.1 = some i.2)
def ReadsValue (x : Result) (i : Item) :=
  Get (getter x i.1) (accessor i.1) 6 i.1.key (.object 6) 2
    (.normal (text i.2),accessor i.1)

theorem exactValueRead {x i} (ok : exactValue x i = true) : ReadsValue x i := by
  have eq : x.atKey i.1 = some i.2 := of_decide_eq_true ok
  have hit : getter x i.1 4 (.object 6) [] (accessor i.1) =
      (.normal (text i.2),accessor i.1) := by
    unfold getter
    rw [eq];rfl
  unfold ReadsValue
  rw [← hit]
  exact ⟨some ⟨2,.accessor (some 4) none false true⟩,
    .parent (o:=instanceObject 2) rfl rfl rfl
      (.own (o:=Subclass.proto i.1.name true) rfl (Object.own_put _ _ _)),.getter⟩

def messageHeap (a : Changes) : Memory :=
  ⟨[{},LocaleOptions.parent,{},TagOrder.table (some 1) a.fields],()⟩

def Diagnostic (a : Changes) :=
  Conversion.Exotic.FromObject LocaleOptions.conversion 11 (messageHeap a) 3 (some .string)
    (.normal (text LocaleOptions.objectText),messageHeap a)

theorem diagnostic (a : Changes) : Diagnostic a := by
  apply Conversion.Exotic.fromObject_iff.mp
  cases a <;> rfl

def before (a : Changes) := (TagOrder.base.allocate (Options.Record.table a.bag)).2
def ready (a : Changes) := Subclass.created (before a) 2

structure Allocated (a : Changes) (s : Text) : Prop where
  target : Subclass.Uses .locale (before a) 3 2 [text s,.object 6]
  node : (ready a).node 7 = some (instanceObject 2)
  retained : (ready a).node 6 = some (TagOrder.table (some 0) a.fields)
  prototype : ∀ r, Lineage.objectGet r (ready a) (.object 7) =
    some (.normal (.object 2),ready a)

theorem allocated (a : Changes) (s : Text) : Allocated a s := by
  refine ⟨Subclass.uses _ _ ⟨_,.own (o:=Subclass.ctor) rfl (Object.own_put _ _ _),.data⟩,
    rfl,?_,fun _ => rfl⟩
  rw [← table];rfl

def stamped := register (fun _ _ => false) 7 .locale
def say (a : Changes) (x : Result) : Option (Outcome Unit Value) :=
  enter stamped Service.locale.name (.object 7) [] (ready a) fun _ _ h =>
    some (.normal (text x.tag),h)

structure Observed (a : Changes) (x : Result) (expected : Text) : Prop where
  found : Get Temporal.Target.plain (ready a) 7 (field "toString") (.object 7) 2
    (.normal (.object 4),ready a)
  actual : say a x = some (.normal (text expected),ready a)
  compared : match a with
    | .dated _ _ => Diagnostic a
    | .full _ _ _ _ => TagOrder.Entries a.fields ∧ ∀ i ∈ a.settings, ReadsValue x i

def matchAll (a : Changes) (x : Result) (expected : Text) :=
  decide (x.tag = expected) && match a with
    | .dated _ _ => true
    | .full _ _ _ _ => a.settings.all (exactValue x)

theorem observed {a x expected} (ok : matchAll a x expected = true) : Observed a x expected := by
  rw [matchAll.eq_def,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨⟨_,.parent (o:=instanceObject 2) rfl rfl rfl
    (.own (o:=Subclass.proto "toString" false) rfl (Object.own_put _ _ _)),.data⟩,?_,?_⟩
  · rw [← ok.1];rfl
  · cases a with
    | dated => exact diagnostic _
    | full => exact ⟨entries _,fun i mem =>
        exactValueRead ((Values.checked_all _ _).mp ok.2 i mem)⟩

end JsProof.Objects.Intl.LocaleOriginal
