import ObjectIntlEmptyOptionsSyntax
import ObjectIntlEmptyOptionsNested
import ObjectIntlCanonicalTag

/-!
Property projections for the three default-value comparisons and for
PluralRules.type and notation. The year field of a best-fit date pattern
is an explicit data assumption. Its absence can expose an inherited value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.EmptyOptions
open Values (Text)
open Options (ascii field)
open Options.Record (string)

def decimal (n : Nat) := Value.primitive (.number (.ofNat n))
def Owner.replacement : Owner → Value
  | .collator => string (ascii "base")
  | .number => decimal 1
  | .dateTime => string (ascii "2-digit")

def Owner.original (year : Text) : Owner → Value
  | .collator => string (ascii "variant")
  | .number => decimal (Digits.Input.fraction {} .decimal).high
  | .dateTime => string year

def defaultResult (k : Key) (v : Value) : Object :=
  ({prototype:=some 0} : Object).put k (.fresh v)

variable {S : Type}
def allocate (h : Heap S) (k : Key) (v : Value) :=
  (h.allocate (defaultResult k v)).2

def ReadsOwn (h : Heap S) (k : Key) (v : Value) :=
  ∀ call, Get call (allocate h k v) h.nodes.length k (.object h.nodes.length)
    2 (.normal v,allocate h k v)

theorem readsOwn (h : Heap S) (k : Key) (v : Value) : ReadsOwn h k v :=
  fun _ => ⟨some ⟨_,.fresh v⟩,.own (h.node_allocate _) (Object.own_put _ _ _),.data⟩

def put (h : Heap S) (o : Object) (k : Key) (v : Value) :=
  h.setNode 0 (o.put k (.fresh v))

def Pollution (h : Heap S) (o : Object) (k : Key) (v : Value) :=
  ∀ call, Set call h 0 k v (.object 0) 2 (.normal true,put h o k v)

theorem writes {h : Heap S} {o : Object} {k : Key} {v}
    (node : h.node 0 = some o) (root : o.prototype = none)
    (opens : o.extensible = true) (absent : o.own k = none) :
    Pollution h o k v :=
  fun _ => ⟨none,.missing node absent root,.absent (.create node absent opens)⟩

def realm : Heap Unit := ⟨[{}],()⟩
def initial (o : Owner) (year : Text) :=
  allocate (fresh realm) (field o.property) (o.original year)
def edited (o : Owner) (year : Text) :=
  put (initial o year) {} (field o.property) o.replacement

/-- Project resolvedOptions to the tested own data property. A locale
producing no year does not meet this date assumption. -/
def Assumption (o : Owner) (year : Text) : Prop := o = .dateTime →
  year = ascii "numeric" ∨ year = ascii "2-digit"

structure Compared (o : Owner) (year : Text) : Prop where
  locale : Canonical.Admitted (ascii "en") (ascii "en")
  digits : o = .number → Digits.Evaluated {} .decimal (.ok ⟨some ⟨0,3⟩,none,1,.auto⟩)
  first : Clean o.service realm
  firstValue : ReadsOwn (fresh realm) (field o.property) (o.original year)
  assign : Pollution (initial o year) {} (field o.property) o.replacement
  changed : (edited o year).node 0 = some (({} : Object).put (field o.property)
    (.fresh o.replacement))
  second : Clean o.service (edited o year)
  same : ReadsOwn (fresh (edited o year)) (field o.property) (o.original year)

theorem compared (o : Owner) (year : Text) : Compared o year :=
  have ok : o.service ≠ .display := by cases o <;> intro bad <;> cases bad
  ⟨Canonical.accepted (by kernel_rfl),fun _ => Digits.evaluated (by kernel_rfl),
    clean ok _,readsOwn _ _ _,writes rfl rfl rfl rfl,rfl,clean ok _,readsOwn _ _ _⟩

def plain : Object := {prototype:=some 0}

theorem absentYear (call : Calls Unit) :
    let k := field "year"
    let v := Owner.dateTime.replacement
    let h := Heap.mk [{},plain] ()
    Get call h 1 k (.object 1) 2 (.normal .undef,h) ∧
    Get call (put h {} k v) 1 k (.object 1) 2 (.normal v,put h {} k v) ∧
    v ≠ .undef := by
  exact ⟨⟨none,.parent (o:=plain) rfl rfl rfl (.missing (o:={}) rfl rfl rfl),.absent⟩,
    ⟨some ⟨0,.fresh Owner.dateTime.replacement⟩,
      .parent (o:=plain) rfl rfl rfl (.own (o:=({} : Object).put (field "year")
        (.fresh Owner.dateTime.replacement)) rfl (Object.own_put _ _ _)),.data⟩,by intro q;cases q⟩

def typed := put realm {} (field "type") (string (ascii "ordinal"))
def ordinal := ({} : Object).put (field "type") (.fresh (string (ascii "ordinal")))
def compact := put typed ordinal (field "notation") (string (ascii "compact"))

def pluralRecord : Object :=
  (defaultResult (field "type") (string (ascii "cardinal"))).put (field "notation")
    (.fresh (string (ascii "standard")))
def pluralResult (h : Heap Unit) := (h.allocate pluralRecord).2

structure Plural : Prop where
  locale : Canonical.Admitted (ascii "en") (ascii "en")
  first : Pollution realm {} (field "type") (string (ascii "ordinal"))
  second : Pollution typed ordinal (field "notation") (string (ascii "compact"))
  defaults : Clean .plural compact
  cardinal : ∀ call, Get call (pluralResult (fresh compact)) (fresh compact).nodes.length
    (field "type") (.object (fresh compact).nodes.length) 2
    (.normal (string (ascii "cardinal")),pluralResult (fresh compact))
  standard : ∀ call, let h := pluralResult (fresh compact)
    Get call (pluralResult h) h.nodes.length (field "notation") (.object h.nodes.length) 2
      (.normal (string (ascii "standard")),pluralResult h)

theorem plural : Plural :=
  ⟨Canonical.accepted (by kernel_rfl),writes rfl rfl rfl rfl,writes rfl rfl rfl rfl,
    clean (by intro q;cases q) _,
    fun _ => ⟨some ⟨_,.fresh _⟩,.own (o:=pluralRecord) rfl rfl,.data⟩,
    fun _ => ⟨some ⟨_,.fresh _⟩,.own (o:=pluralRecord) rfl rfl,.data⟩⟩

end JsProof.Objects.Intl.EmptyOptions
