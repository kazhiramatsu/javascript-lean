import Test262ModuleDeferredRun

/-! An independent trigger rule for all operations in this grammar.
    No proof here assumes an assertion or a concrete export name. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
namespace JsProof.Test262.ModuleDeferred
open ModuleNamespace (Key Descriptor)

def usesExports : Key → Bool
  | .name x => decide (x ≠ "then")
  | _ => false

def Operation.triggers : Operation → Bool
  | .reflect _ | .assign .. => false
  | .ownKeys _ => true
  | .read _ k | .contains _ k | .descriptor k | .remove k | .define k _
  | .field k _ | .superSet k _ => usesExports k

def initial : Cell Log := ⟨[],none⟩

def after (d : Dependency) (trigger : Bool) (log : Log := []) : Cell Log :=
  if trigger then ⟨log ++ [d.event],some (.ok ())⟩ else ⟨log,none⟩

private theorem absent_descriptor (d : Dependency) (x : String) (log : Log)
    (t : x ≠ "then") (h : x ≠ d.decl.name) :
    own d.linked (.name x) ⟨log,none⟩ = (.ok none,after d (usesExports (.name x)) log) ∧
      own d.linked (.name x) (after d (usesExports (.name x)) log) =
        (.ok none,after d (usesExports (.name x)) log) := by
  have missing : d.linked.names.any (fun y => decide (x = y)) = false := by
    change (decide (x = d.decl.name) || false) = false
    rw [decide_eq_false h]
    rfl
  have key : mapped (.name x) = some x := by rw [mapped,ite_eq_right t]
  have forces : usesExports (.name x) = true := decide_eq_true t
  rw [own,key,forces,after]
  have effect : d.linked.body log = (.ok (),log ++ [d.event]) := rfl
  simp only [ite_true,exports,evaluate,next,effect,finish,missing,Bool.false_eq_true,ite_false]
  exact ⟨trivial,trivial⟩

theorem descriptors (d : Dependency) (k : Key) (log : Log) :
    ∃ desc, own d.linked k ⟨log,none⟩ = (.ok desc,after d (usesExports k) log) ∧
      own d.linked k (after d (usesExports k) log) = (.ok desc,after d (usesExports k) log) := by
  cases k with
  | tag | fresh | iterator => exact ⟨_,rfl,rfl⟩
  | name x =>
    by_cases t : x = "then"
    · subst x; exact ⟨_,rfl,rfl⟩
    cases d with
    | mk event decl =>
      cases decl with
      | thenFunction =>
        exact ⟨none,absent_descriptor _ _ _ t t⟩
      | exported n =>
        by_cases h : x = "exported"
        · subst x; exact ⟨_,rfl,rfl⟩
        exact ⟨none,absent_descriptor _ _ _ t h⟩

theorem membership (d : Dependency) (k : Key) (log : Log) :
    ∃ b, has d.linked k ⟨log,none⟩ = (.ok b,after d (usesExports k) log) := by
  cases k with
  | tag | fresh | iterator => exact ⟨_,rfl⟩
  | name x =>
    by_cases t : x = "then"
    · subst x; exact ⟨_,rfl⟩
    refine ⟨d.linked.names.any (fun y => decide (x = y)),?_⟩
    simp only [has,mapped,t,ite_false]
    simp [after,usesExports,t]
    rfl

theorem caught_effect {σ : Type} (f : Action σ Bool) {s t b}
    (h : f s = (.ok b,t)) : caught (checked f) s = (.ok (),t) := by
  cases b <;> simp only [caught,checked,next,h] <;> rfl

theorem definitions (d : Dependency) (k : Key) (c : ModuleNamespace.Change) (log : Log) :
    ∃ b, defineOwn d.linked k c ⟨log,none⟩ = (.ok b,after d (usesExports k) log) := by
  obtain ⟨desc,first,_⟩ := descriptors d k log
  refine ⟨desc.any (fun z => ModuleNamespace.compatible z c),?_⟩
  rw [defineOwn,next,first]
  rfl

theorem writes (d : Dependency) (k : Key) (v : ModuleLive.V) (log : Log) :
    ∃ b, receiverSet d.linked k v ⟨log,none⟩ = (.ok b,after d (usesExports k) log) := by
  obtain ⟨desc,first,again⟩ := descriptors d k log
  cases desc with
  | none =>
    refine ⟨false,?_⟩
    simp only [receiverSet,next,first,createData,defineOwn,again]
    rfl
  | some desc =>
    refine ⟨if desc.writable then ModuleNamespace.compatible desc {value := some v} else false,?_⟩
    cases h : desc.writable <;>
      simp only [receiverSet,next,first,h,Bool.false_eq_true,ite_true,ite_false,defineOwn,again] <;> rfl

theorem operation_rule (d : Dependency) (owner : String) (op : Operation) (log : Log) :
    execute d.linked owner op ⟨log,none⟩ = (.ok (),after d op.triggers log) := by
  cases op with
  | reflect q => cases q <;> rfl
  | assign => rfl
  | ownKeys => rfl
  | read _ k =>
    obtain ⟨desc,h,_⟩ := descriptors d k log
    simp only [execute,ignoreValue,get,next,h,finish,Operation.triggers]
  | contains _ k =>
    obtain ⟨b,h⟩ := membership d k log
    simp only [execute,ignoreValue,next,h,finish,Operation.triggers]
  | descriptor k =>
    obtain ⟨desc,h,_⟩ := descriptors d k log
    simp only [execute,ignoreValue,next,h,finish,Operation.triggers]
  | remove k =>
    obtain ⟨b,h⟩ := membership d k log
    apply caught_effect _ (b:= !b)
    simp only [deleteKey,next,h,finish,Operation.triggers]
  | define k text =>
    obtain ⟨_,h⟩ := definitions d k {value := some (.scalar (.text text))} log
    exact caught_effect _ h
  | field k n =>
    obtain ⟨_,h⟩ := definitions d k {value := some (numeric n), configurable := some true, enumerable := some true, writable := some true} log
    exact caught_effect _ h
  | superSet k n =>
    obtain ⟨_,h⟩ := writes d k (numeric n) log
    exact caught_effect _ h

end JsProof.Test262.ModuleDeferred
