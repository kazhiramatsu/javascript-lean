import Test262DeleteArgsDelete

/-!
Evaluate the call, delete the target, bind or retain the status, and
read the same target again. A true conjunction requires both compares.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteArgs
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ArgumentScripts (Frame Link Refreshed)
open DescriptorScripts (bindName)

abbrev World := Frame

def data (f : Frame) (k : Key) : Option V := do
  let .object id ← DescriptorScripts.lookup f.heap "arguments" | none
  match ← Objects.search f.heap id k f.heap.nodes.length with
  | none => return .undef
  | some ⟨_,.data v ..⟩ => return v
  | _ => none

def read (f : Frame) : Target → Option V
  | .binding name => DescriptorScripts.lookup f.heap name
  | .slot i => data f (Assign.indexKey i)
  | .callee => data f ArgumentScripts.calleeKey

def compare : Comparison → V → V → Bool
  | .same,x,y => decide (x = y)
  | .different,x,y => decide (x ≠ y)
  | .strictEq,x,y => ObjectBox.strict x y

def keep (f : Frame) (stored result : Bool) : Frame :=
  if stored then {f with heap := bindName f.heap "d" (flag result)} else f

def observed (f : Frame) (stored result : Bool) : Option V :=
  if stored then DescriptorScripts.lookup f.heap "d" else some (flag result)

def Program.run (strict : Bool) (p : Program) : Option World := do
  let f ← ArgumentScripts.enter strict p.call
  let (result,g) ← remove strict f p.target
  let h := keep g p.stored result
  let d ← observed h p.stored result
  guard (decide (d = flag p.status))
  let v ← read h p.target
  guard (compare p.cmp v p.expected)
  return h

def Program.check (strict : Bool) (p : Program) := (p.run strict).isSome
def Program.both (p : Program) := p.check false && p.check true
def Program.sloppy (p : Program) := p.check false && !p.check true
def Program.strictOnly (p : Program) := p.check true && !p.check false

def Passed (strict : Bool) (p : Program) (h : World) : Prop :=
  ∃ f result g v, ArgumentScripts.Entered strict p.call f ∧
    Deleted strict f p.target result g ∧ h = keep g p.stored result ∧
    observed h p.stored result = some (flag p.status) ∧ read h p.target = some v ∧
    compare p.cmp v p.expected = true

variable {strict : Bool} {p : Program} {h : World}

theorem run_iff : p.run strict = some h ↔ Passed strict p h := by
  unfold Program.run
  constructor
  · intro ok
    obtain ⟨f,entered,ok⟩ := unpack ok
    obtain ⟨⟨result,g⟩,deleted,ok⟩ := unpack ok
    obtain ⟨d,seen,ok⟩ := unpack ok
    obtain ⟨_,status,ok⟩ := unpack ok
    obtain ⟨v,value,ok⟩ := unpack ok
    obtain ⟨_,cmp,done⟩ := unpack ok
    cases done
    rw [of_decide_eq_true (guarded status)] at seen
    exact ⟨_,_,_,_,ArgumentScripts.enter_iff.mp entered,remove_iff.mp deleted,rfl,seen,value,
      guarded cmp⟩
  · rintro ⟨f,result,g,v,entered,deleted,rfl,seen,value,cmp⟩
    refine repack (ArgumentScripts.enter_iff.mpr entered) (repack (remove_iff.mpr deleted)
      (repack seen (repack (x := ()) ?_ (repack value (repack (x := ()) ?_ rfl)))))
    · rw [decide_eq_true rfl]; rfl
    · rw [cmp]; rfl

theorem observed_result (f : Frame) (stored result : Bool) :
    observed (keep f stored result) stored result = some (flag result) := by
  cases stored <;> rfl

theorem Passed.severed {i : Nat} (ok : Passed strict p h) (slot : p.target = .slot i)
    (positive : p.status = true) :
    (∃ o, h.heap.node h.id = some o ∧ o.own (Assign.indexKey i) = none) ∧
    ∀ l, l ∈ h.links → l.key ≠ Assign.indexKey i := by
  obtain ⟨f,result,g,_,_,deletion,rfl,seen,_,_⟩ := ok
  rw [slot] at deletion
  change Member strict f (Assign.indexKey i) result g at deletion
  have success : result = true := by
    rw [observed_result,positive] at seen
    cases result <;> cases seen
    rfl
  cases success
  obtain ⟨_,gone,links⟩ := deletion.severed
  cases p.stored <;> exact ⟨gone,fun l mem => (links l mem).2⟩

theorem check_iff : p.check strict = true ↔ ∃ last, Passed strict p last := by
  rw [Program.check]
  constructor
  · intro ok
    cases hit : p.run strict with
    | none => rw [hit] at ok; cases ok
    | some last => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨last,proof⟩
    rw [run_iff.mpr proof]; rfl

theorem Passed.unique {u : World} (a : Passed strict p h) (b : Passed strict p u) :
    h = u := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed strict p h

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check strict = true) : Pass strict (script strict src) := by
  obtain ⟨h,ok⟩ := check_iff.mp checked
  exact ⟨ts,p,h,lexedWith lexAll bind comment lex strict,read,ok⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  rw [Program.both,Bool.and_eq_true] at checked
  cases mode with
  | false => exact pass bind comment lex read checked.1
  | true => exact pass bind comment lex read checked.2

theorem passSloppy {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.sloppy = true) : Pass false (script false src) := by
  rw [Program.sloppy,Bool.and_eq_true] at checked
  exact pass bind comment lex read checked.1

theorem passStrict {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.strictOnly = true) : Pass true (script true src) := by
  rw [Program.strictOnly,Bool.and_eq_true] at checked
  exact pass bind comment lex read checked.1
end JsProof.Test262.DeleteArgs
