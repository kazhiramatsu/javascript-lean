import ObjectIntlOptionRange

/-!
Ordinary primitive option bags. A constructor's GetOption sites can
be evaluated against a small finite association list. Correctness below
connects each lookup to ordinary [[Get]], including inherited absence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Record
open Values (Text)

abbrev Bag := List (String × Value)
def string (v : Text) := Value.primitive (.text v)
def table : Bag → Object
  | [] => {prototype:=some 0}
  | (k,v)::rest => (table rest).put (field k) (.fresh v)

def lookup (k : Key) : Bag → Option Value
  | [] => none
  | (name,v)::rest => if k = field name then some v else lookup k rest

def read (b : Bag) (k : String) := (lookup (field k) b).getD .undef

theorem own (b : Bag) (k : Key) :
    (table b).own k = (lookup k b).map Descriptor.fresh := by
  induction b with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨name,v⟩ := pair
    by_cases same : k = field name
    · subst k
      rw [table,Object.own_put,lookup,ite_eq_left rfl]
      rfl
    · rw [table,Object.own_put_other _ same,lookup,ite_eq_right same,ih]

theorem parent (b : Bag) : (table b).prototype = some 0 := by
  induction b with
  | nil => rfl
  | cons pair rest ih => cases pair; exact ih

def initial (b : Bag) : Heap Unit := ⟨[{},table b],()⟩

theorem fetched (b : Bag) (k : String) (call : Calls Unit) :
    Get call (initial b) 1 (field k) (.object 1) 2 (.normal (read b k),initial b) := by
  have desc := own b (field k)
  unfold read
  cases value : lookup (field k) b with
  | none =>
    rw [value] at desc
    exact ⟨none,.parent (o:=table b) rfl desc (parent b) (.missing (o:={}) rfl rfl rfl),.absent⟩
  | some v =>
    rw [value] at desc
    exact ⟨some ⟨1,.fresh v⟩,.own (o:=table b) rfl desc,.data⟩

def fallback (s : Service) (name : String) : Option Text :=
  if name = "localeMatcher" then some (ascii "best fit")
  else match s,name with
  | .display,"style" | .list,"style" | .relative,"style" => some (ascii "long")
  | .display,"fallback" => some (ascii "code")
  | .display,"languageDisplay" => some (ascii "dialect")
  | .list,"type" => some (ascii "conjunction")
  | .relative,"numeric" => some (ascii "always")
  | .segmenter,"granularity" => some (ascii "grapheme")
  | _,_ => none

def decode (s : Service) (k : String) (v : Value) : Option Text := do
  let choices ← memberChoices s (field k)
  if v = .undef then fallback s k
  else
    let .normal t ← Range.codec.asText v | none
    let .accepted actual := validate choices t | none
    return actual

inductive Applied (b : Bag) (s : Service) (k : String) : Value → Text → Prop where
  | missing : memberChoices s (field k) = some choices →
      fallback s k = some t → Applied b s k .undef t
  | converted : memberChoices s (field k) = some choices → v ≠ .undef →
      Strings.Coerced Range.ops (initial b) v .string Range.codec.asText (.normal value,initial b) →
      validate choices value = .accepted t → Applied b s k v t

theorem decoded (b : Bag) {s k v t} (ok : decode s k v = some t) :
    Applied b s k v t := by
  unfold decode at ok
  obtain ⟨choices,domain,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  next eq => exact eq.symm ▸ Applied.missing domain ok
  next ne =>
    obtain ⟨result,text,ok⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | normal value =>
      dsimp only at ok
      cases found : validate choices value with
      | rangeError => rw [found] at ok; cases ok
      | accepted actual =>
        rw [found] at ok
        cases ok
        exact .converted domain ne (Range.direct text) found
    | typeError | throwValue => cases ok

end JsProof.Objects.Intl.Options.Record
