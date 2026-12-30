import ObjectIntlFilterResult
import ObjectIntlCanonicalEffect
import ObjectIntlLocaleCases

/-!
Boxed Number and Boolean have no length in the clean realm. Resolving
the entire prototype chain yields undefined, NaN then ToLength zero.
This differs from using the same primitive as an array element.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Filter
open Values (Text)
open Canonical (Tags normal Traversed collectInput)
open ArraySearch (toLength truncate)
open Assign (lengthKey)

def code : Strings.Ops State := ⟨Canonical.Effect.codec,
  ⟨fun _ _ _ => none,fun _ _ => false,fun _ _ _ _ => none⟩,11,fun _ _ => none⟩

def listAPI : Canonical.Ops State :=
  ⟨{ops .plain with get:=fun h i k => get (calls .plain) h i k (.object i) 3},
    code,fun _ _ => none,5,2⟩

def call (_this locale options : Value) (h : Memory) (m : Match) : Option (Outcome State Value) :=
  Outcome.after (collectInput listAPI h locale) fun tags => fun t => applyFilter .plain options t tags m

def noArguments := start .plain
def explicit (choice : Choice) := choice.caller noArguments

structure EmptyResult (h t : Memory) (v : Value) (c : Choice) : Prop where
  priority : collectInput listAPI h v = some (.normal [],c.caller t)
  filtered : ∀ m, Applied t c [] m
  returned : ∀ self m, call self v (c.input t) h m = some (zero (c.ready t))
  array : Created (c.ready t)

theorem complete {h t : Memory} {v : Value} {c : Choice}
    (input : collectInput listAPI h v = some (.normal [],c.caller t)) :
    EmptyResult h t v c := by
  have result := fun m => applied (xs:=[]) t c m (by decide)
  refine ⟨input,result,?_,created _⟩
  intro self m
  rw [call,input]
  exact (result m).result

theorem missing : EmptyResult noArguments noArguments .undef .absent :=
  complete rfl

theorem empty (c : Choice) :
    EmptyResult (explicit c) noArguments (.object 9) c := by
  have length : listAPI.indexed.get (explicit c) 9 lengthKey =
      some (.normal (ArrayCallback.indexValue 0),explicit c) := by cases c <;> rfl
  have number : Strings.Coerced listAPI.strings (explicit c) (ArrayCallback.indexValue 0) .number
      listAPI.strings.codec.asNumber (.normal (.ofNat 0),explicit c) := Strings.coerce_iff.mp rfl
  have parsed : Traversed listAPI 9 (explicit c) (.normal [],explicit c) := by
    refine .normal length (.normal number ?_)
    rw [ArraySearch.length_nat (n:=0) (by decide)]
    rfl
  exact complete (Canonical.scan_iff.mpr parsed)

def wrapper (proto : Nat) : Object := {prototype:=some proto}
def unpacked (v : Value) (proto : Nat) : Memory :=
  {(noArguments.allocate (wrapper proto)).2 with extra:=remember {} 10 v}

structure Boxed (v : Value) (proto : ObjectId) : Prop where
  boxed : ArraySearch.toObject listAPI.indexed noArguments v =
    some (.normal 10,unpacked v proto)
  brand : (unpacked v proto).node 10 = some (wrapper proto)
  payload : (unpacked v proto).extra.slot = some (10,v)
  absent : Get (calls .plain) (unpacked v proto) 10 lengthKey (.object 10) 3
    (.normal .undef,unpacked v proto)
  length : Traversed listAPI 10 (unpacked v proto) (.normal [],unpacked v proto)
  result : EmptyResult noArguments (unpacked v proto) v .absent
  element : Locales.Fails (.element v) .type

theorem boxedVisit {v proto}
    (absent : Get (calls .plain) (unpacked v proto) 10 lengthKey (.object 10) 3
      (.normal .undef,unpacked v proto)) :
    Traversed listAPI 10 (unpacked v proto) (.normal [],unpacked v proto) := by
  have number : Strings.Coerced listAPI.strings (unpacked v proto) .undef .number
      listAPI.strings.codec.asNumber (.normal .nan,unpacked v proto) := Strings.coerce_iff.mp rfl
  exact .normal (get_iff.mp absent) (.normal number rfl)

theorem five : Boxed (ArrayCallback.indexValue 5) 3 := by
  have absent : Get (calls .plain) (unpacked (ArrayCallback.indexValue 5) 3) 10 lengthKey
    (.object 10) 3 (.normal .undef,unpacked (ArrayCallback.indexValue 5) 3) := get_iff.mpr rfl
  have path := boxedVisit absent
  exact ⟨rfl,rfl,rfl,absent,path,complete (Canonical.scan_iff.mpr path),.element (Locales.wrong rfl)⟩

theorem truth : Boxed (.primitive (.flag true)) 1 := by
  have absent : Get (calls .plain) (unpacked (.primitive (.flag true)) 1) 10 lengthKey
    (.object 10) 3 (.normal .undef,unpacked (.primitive (.flag true)) 1) := get_iff.mpr rfl
  have path := boxedVisit absent
  exact ⟨rfl,rfl,rfl,absent,path,complete (Canonical.scan_iff.mpr path),.element (Locales.wrong rfl)⟩

theorem nullValue (self opts : Value) (m : Match) :
    call self (.primitive .null) opts noArguments m = some (.typeError,noArguments) := rfl

end JsProof.Objects.Intl.Filter
