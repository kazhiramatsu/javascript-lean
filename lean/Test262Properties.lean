import Test262PropertySites

/-! A selected program is a single complete call to verifyProperty in a
fresh Script realm. Standard method paths and callable identities are
parameters. The helper observes ordinary data descriptors. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Properties
open Objects

-- Every target object with the specified entry works. Other properties,
-- prototypes and user state may vary. The probe deletes the tested entry.
def Executes (s : Statement) (p : Site) : Prop :=
  ∀ (S : Type) (call : Calls S) (h : Heap S) (i fn : ObjectId) (o : Object),
    h.node i = some o → o.own s.key = some (p.descriptor fn) →
      ∃ after, Probed call h i s.key (p.original fn) p.trial p.writable after

theorem executes (s : Statement) (p : Site) (safe : p.entry.length ≤ 2^53) :
    Executes s p :=
  fun _ call _ _ fn _ node own => probed call node own (p.distinct fn safe)

def Matches (s : Statement) (p : Site) : Prop :=
  s.writable = p.writable ∧ s.enumerable = false ∧ s.configurable = true ∧
    ∀ fn v, s.value = some v → v.value = p.original fn

def Statement.normal (table : Table) (s : Statement) : Prop :=
  ∃ p, lookup table s = some p ∧ p.entry ∈ table ∧ p.entry.locate s = some p.field ∧
    p.entry.decodes = true ∧ p.entry.length ≤ 2^53 ∧ Matches s p ∧ Executes s p

def Statement.check (table : Table) (s : Statement) : Bool :=
  match lookup table s with
  | none => false
  | some p =>
    p.entry.decodes && decide (p.entry.length ≤ 2^53) && decide (s.writable = p.writable) &&
      !s.enumerable && s.configurable && s.expects (p.original 0)

theorem Statement.check_iff (table : Table) (s : Statement) :
    s.check table = true ↔ s.normal table := by
  unfold Statement.check
  cases hit : lookup table s with
  | none =>
    constructor
    · intro eq; cases eq
    · rintro ⟨_,yes,_⟩
      rw [hit] at yes
      cases yes
  | some p =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
    constructor
    · rintro ⟨⟨⟨⟨⟨decodes,safe⟩,w⟩,e⟩,c⟩,value⟩
      obtain ⟨mem,slot⟩ := lookup_site hit
      refine ⟨p,hit,mem,slot,decodes,safe,⟨w,e,c,?_⟩,executes s p safe⟩
      intro fn
      exact (s.expects_iff _).mp ((s.identity_irrelevant p fn).trans value)
    · rintro ⟨p',yes,_,_,decodes,safe,⟨w,e,c,value⟩,_⟩
      cases Option.some.inj (hit.symm.trans yes)
      exact ⟨⟨⟨⟨⟨decodes,safe⟩,w⟩,e⟩,c⟩,(s.expects_iff _).mpr (value 0)⟩

-- Exhibit a concrete target so the universal property does not rely on
-- an uninhabited precondition. Other identities are quantified in Executes.
def representative (s : Statement) (p : Site) : Heap Unit :=
  ⟨[{ properties := [(s.key,p.descriptor 1)] },{}],()⟩

theorem Executes.realized {s : Statement} {p : Site} (run : Executes s p)
    (call : Calls Unit) :
    ∃ after, Probed call (representative s p) 0 s.key (p.original 1) p.trial p.writable after := by
  refine run Unit call _ 0 1 { properties := [(s.key,p.descriptor 1)] } rfl ?_
  exact Object.own_put ({} : Object) s.key (p.descriptor 1)

inductive Completes (table : Table) : List Statement → Prop where
  | single : Statement.normal table s → Completes table [s]

def check (table : Table) : List Statement → Bool
  | [s] => s.check table
  | _ => false

theorem completes_iff (table : Table) (ss : List Statement) :
    check table ss = true ↔ Completes table ss := by
  cases ss with
  | nil => exact ⟨fun h => (by cases h),fun h => (by cases h)⟩
  | cons s rest =>
    cases rest with
    | nil =>
      exact ⟨fun ok => .single ((s.check_iff table).mp ok),
        fun h => by cases h with | single done => exact (s.check_iff table).mpr done⟩
    | cons => exact ⟨fun h => (by cases h),fun h => (by cases h)⟩

def Pass (table : Table) (strict : Bool) (effective : String) : Prop :=
  ∃ ts ss, Lexed strict effective ts ∧ parse ts = some ss ∧ ss ≠ [] ∧ Completes table ss

theorem pass (table : Table) {src header body : String} {ts : Values.Source.Tokens}
    {ss : List Statement}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : Values.Source.lexAll body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : check table ss = true) (strict : Bool) :
    Pass table strict (script strict src) :=
  ⟨ts,ss,lexed bind comment tokens strict,parsed,nonempty,(completes_iff table ss).mp ok⟩

-- ECMA-262, 16th edition, §28.1.1–13. The heading's required parameter
-- count determines length. Optional newTarget and receiver are excluded.
private def method (key : String) (length : Nat) : Method :=
  ⟨["Reflect"],key,key,length⟩

def reflect : Table :=
  [method "apply" 3, method "construct" 2, method "defineProperty" 3,
   method "deleteProperty" 2, method "get" 2, method "getOwnPropertyDescriptor" 2,
   method "getPrototypeOf" 1, method "has" 2, method "isExtensible" 1,
   method "ownKeys" 1, method "preventExtensions" 1, method "set" 3,
   method "setPrototypeOf" 2]

end JsProof.Test262.Properties
