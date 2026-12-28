import Test262TemporalProperty
import Test262PropertyResults
import ObjectGlobalBinding

/-!
Read an optional SameValue assertion immediately before a destructive
propertyHelper probe. The receiver of verifyProperty(this, ...) denotes
the Script global in either mode. On a fresh global a bare intrinsic name
and that property refer to the same slot. Module code is excluded.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.MethodMetadata
open Values Properties Objects

abbrev Program := TemporalMetadata.Program
abbrev Tokens := Source.Tokens
abbrev lexAll := Source.lexAll

def firstRoot : Tokens → String
  | ⟨.word "assert",_,_⟩ :: ⟨.dot,_,_⟩ :: ⟨.word "sameValue",_,_⟩ ::
      ⟨.lp,_,_⟩ :: ⟨.word "typeof",_,_⟩ :: ⟨.word name,_,_⟩ :: _ => name
  | ⟨.word "assert",_,_⟩ :: ⟨.dot,_,_⟩ :: ⟨.word "sameValue",_,_⟩ ::
      ⟨.lp,_,_⟩ :: ⟨.word name,_,_⟩ :: _ => name
  | _ => ""

def parse (ts : Tokens) : Option Program := TemporalMetadata.parseWith (firstRoot ts) ts

def atRoot (s : Statement) : Statement :=
  if s.target = ["this"] then {s with target := []} else s

def canonical (p : Program) : Program := {p with descriptor := atRoot p.descriptor}

theorem property (s : Statement) : (atRoot s).key = s.key := by
  unfold atRoot
  split <;> rfl

theorem stable (table : Table) {a b : Statement}
    (receiver : a.target = b.target) (name : a.property = b.property) :
    Properties.lookup table (atRoot a) = Properties.lookup table (atRoot b) := by
  unfold atRoot
  rw [receiver]
  split <;> exact lookup_path_only _ (by first | exact receiver | rfl) name

def check (table : Table) (p : Program) :=
  TemporalMetadata.checkFor (fun _ => table) (canonical p)

def GlobalRead (strict : Bool) (s : Statement) (site : Site) : Prop :=
  s.target = ["this"] →
    ∀ (S : Type) (call : Calls S) (h : Heap S) i fn o, h.node i = some o →
      o.own s.key = some (site.descriptor fn) →
      TopLevel.Goal.thisValue i (.script strict) = .object i ∧
      Get call h i s.key (.object i) 1 (.normal (site.original fn),h)

structure Verified (strict : Bool) (table : Table) (p : Program) : Prop where
  reads : TemporalMetadata.VerifiedFor (fun _ => table) (canonical p)
  helper : ∃ site, Properties.lookup table (atRoot p.descriptor) = some site ∧
    GlobalRead strict p.descriptor site ∧ UniqueOutcome p.descriptor site ∧
    ∀ call, ∃ after, Probed call (representative p.descriptor site) 0 p.descriptor.key
      (site.original 1) site.trial site.writable after

theorem verified {table : Table} {p : Program} (ok : check table p = true) (strict : Bool) :
    Verified strict table p := by
  have valid := TemporalMetadata.verifiedFor (fun _ => table) (program := canonical p) ok
  refine ⟨valid,?_⟩
  obtain ⟨site,hit,_,_,_,_,run⟩ := valid
  have probe : Executes p.descriptor site := by
    change Executes (atRoot p.descriptor) site at run
    unfold Executes at run
    rw [property] at run
    exact run
  refine ⟨site,hit,?_,probe.outcome,probe.realized⟩
  intro _ _ _ _ _ _ _ node own
  exact ⟨rfl,_,Search.own node own,Objects.Read.data⟩

def Pass (table : Table) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, Lexed strict effective ts ∧ parse ts = some p ∧ Verified strict table p

theorem pass {table : Table} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check table p = true) (strict : Bool) : Pass table strict (script strict src) :=
  ⟨ts,p,lexed bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.MethodMetadata
