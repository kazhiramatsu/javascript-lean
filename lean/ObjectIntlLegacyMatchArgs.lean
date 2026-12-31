import ObjectIntlLegacyMatchState
import ObjectIntlCatalog
import ObjectIntlLocaleKind
import ObjectIntlRecord

/-!
Successful, non-callback Intl initialization inputs. The five
shapes are scalars and ordinary data only. The return object is never
used, so no particular sort order, time zone when omitted, digit set
or C++ formatter representation is required.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LegacyMatch
open Options (field ascii)
open Options.Record (Bag table string)
open RegExpLegacyAccess (World Convert)
open Values (Text)

inductive Setup where
  | collation | calendar | utc | numerals | euros
  deriving Repr, Lean.ToExpr, DecidableEq

def Setup.service : Setup → Service
  | .collation => .collator
  | .calendar | .utc => .dateTime
  | .numerals | .euros => .number

def Setup.tag : Setup → String
  | .collation => "de-DE-u-co-phonebk"
  | .calendar | .utc => "de-DE-u-ca-gregory"
  | .numerals | .euros => "de-DE-u-nu-latn"

def Setup.bag : Setup → Bag
  | .utc => [("timeZone",string (ascii "UTC"))]
  | .euros => [("currency",string (ascii "EUR")),("style",string (ascii "currency"))]
  | _ => []

def Setup.options (a : Setup) : Object :=
  {table a.bag with prototype:= if a.bag.isEmpty then none else some 2}

def Setup.args (a : Setup) (i : ObjectId) :=
  let arg := string (ascii a.tag)
  if a.bag.isEmpty then [arg] else [arg,.object i]

def Setup.prototype : Setup → ObjectId
  | .collation => 3 | .calendar | .utc => 5 | .numerals | .euros => 7

def Setup.target (a : Setup) := a.prototype + 1

def ctor (p : ObjectId) : Object :=
  ({} : Object).put ConstructorRealm.protoKey (.data (.object p) false false false)

variable {S : Type} {h : World S}

structure Realm (h : World S) : Prop extends Ready h where
  root : h.node 2 = some {}
  service : ∀ a : Setup, h.node a.target = some (ctor a.prototype)

def initial (s : S) : World S :=
  ⟨[RegExpLegacyAccess.constructor none,snapshot,{},{},ctor 3,{},ctor 5,{},ctor 7] ++
    List.replicate 28 ({} : Object), RegExpLegacyAccess.initial s⟩

theorem start (s : S) : Realm (initial s) :=
  ⟨⟨rfl,rfl,fun _ => rfl⟩,rfl,fun a => by cases a <;> rfl⟩

theorem Realm.allocated (r : Realm h) (o : Object) : Realm (h.allocate o).2 :=
  ⟨⟨Heap.allocate_preserves r.owner o,Heap.allocate_preserves r.record o,r.reset⟩,
    Heap.allocate_preserves r.root o,fun a => Heap.allocate_preserves (r.service a) o⟩

theorem Realm.resetByMatch (r : Realm h) : Realm (reset h) :=
  ⟨prepare r.owner r.record,r.root,r.service⟩

theorem optionGet (r : Realm h) {a : Setup} {i}
    (given : h.node i = some a.options) (k : String) (call : Calls (RegExpLegacyAccess.State S)) :
    Get call h i (field k) (.object i) 2 (.normal (Options.Record.read a.bag k),h) := by
  have desc : a.options.own (field k) =
      (Options.Record.lookup (field k) a.bag).map Descriptor.fresh := Options.Record.own _ _
  unfold Options.Record.read
  cases value : Options.Record.lookup (field k) a.bag with
  | some v =>
    rw [value] at desc
    exact ⟨_,.own given desc,.data⟩
  | none =>
    rw [value] at desc
    cases empty : a.bag.isEmpty with
    | true =>
      have no : a.options.prototype = none := by rw [Setup.options,empty];rfl
      exact ⟨none,.missing given desc no,.absent⟩
    | false =>
      have yes : a.options.prototype = some 2 := by rw [Setup.options,empty];rfl
      exact ⟨none,.parent given desc yes (.missing r.root rfl rfl),.absent⟩

inductive Tag : Service → Text → Prop where
  | co (x) : LocaleOptions.typePart x = true →
      Tag .collator (ascii "de-DE-u-co-" ++ x)
  | ca (x) : LocaleOptions.typePart x = true →
      Tag .dateTime (ascii "de-DE-u-ca-" ++ x)
  | nu (x) : LocaleOptions.typePart x = true →
      Tag .number (ascii "de-DE-u-nu-" ++ x)

theorem typed (a : Setup) : Tag a.service (ascii a.tag) := by
  cases a with
  | collation => exact .co (ascii "phonebk") rfl
  | calendar | utc => exact .ca (ascii "gregory") rfl
  | numerals | euros => exact .nu (ascii "latn") rfl

inductive Valid : Service → Text → Bag → Prop where
  | plain (k tag) : Tag k tag → Valid k tag []
  | utc (tag) : Tag .dateTime tag →
    Valid .dateTime tag [("timeZone",string (ascii "UTC"))]
  | currency (tag code) : Tag .number tag → Catalogue.currency code = true →
    Valid .number tag [("currency",string code),("style",string (ascii "currency"))]

theorem valid (a : Setup) : Valid a.service (ascii a.tag) a.bag := by
  have ok := typed a
  cases a with
  | utc => exact .utc _ ok
  | euros => exact .currency _ _ ok rfl
  | _ => exact .plain _ _ ok

end JsProof.Objects.Intl.LegacyMatch
