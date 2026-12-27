import ObjectGlobalBinding

/-!
A Script var has an ordinary mutable, enumerable, non-configurable
global property. Once installed, both reads and writes select this
property for any call hooks, including an inherited __proto__ accessor.
A module var uses a separate binding even for a frozen global object.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.TopLevel

variable {env next : Env} {key : Key} {kind : Kind} {v : Value}

theorem declare_module (absent : find key env.locals = none) :
    env.declare .module key kind = some (env.push key kind.initial) := by
  unfold Env.declare
  rw [absent]
  rfl

theorem declare_target (ok : env.declare .module key kind = some next) :
    next.target = env.target := by
  cases hit : find key env.locals with
  | none =>
    rw [declare_module hit] at ok
    cases ok
    rfl
  | some c =>
    unfold Env.declare at ok
    rw [hit] at ok
    contradiction

theorem init_target (ok : env.initialize key v = some next) :
    next.target = env.target := by
  rw [Env.initialize] at ok
  cases hit : find key env.locals with
  | none => rw [hit] at ok; contradiction
  | some c =>
    rcases c with ⟨_|old,w⟩
    · rw [hit] at ok
      cases ok
      rfl
    · rw [hit] at ok
      contradiction

theorem set_target (ok : env.assign .module key v = some next) :
    next.target = env.target := by
  unfold Env.assign at ok
  cases hit : find key env.locals with
  | none => rw [hit] at ok; contradiction
  | some c =>
    rcases c with ⟨_|old,w⟩
    · rw [hit] at ok
      contradiction
    · cases w <;> rw [hit] at ok
      · contradiction
      · cases ok
        rfl

theorem module_shadow (absent : find key env.locals = none) (value : Value) :
    ∃ start finish,
      env.declare .module key .variable = some start ∧
      start.read .module key = some .undef ∧ start.target = env.target ∧
      start.assign .module key value = some finish ∧
      finish.read .module key = some value ∧ finish.target = env.target ∧
      ∀ other, key ≠ other → finish.read .module other = env.read .module other := by
  let start := env.push key Kind.variable.initial
  refine ⟨start,start.push key ⟨some value,true⟩,declare_module absent,read_head ..,rfl,
    assign_head ..,read_head ..,rfl,?_⟩
  intro q ne
  exact (read_other _ _ ne _).trans (read_other _ _ ne _)

def globalWrite (env : Env) (k : Key) (value : Value) : Env :=
  { env with target := env.target.put k (varProperty value) }

theorem declare_script (absent : find key env.locals = none)
    (fresh : env.target.own key = none) (openForWrite : env.target.extensible = true)
    (strict : Bool) :
    env.declare (.script strict) key .variable = some (globalWrite env key .undef) := by
  simp only [Env.declare,absent,fresh,openForWrite]
  rfl

theorem read_script (absent : find key env.locals = none) (strict : Bool) (value : Value) :
    (globalWrite env key value).read (.script strict) key = some value := by
  simp only [Env.read,globalWrite,absent,Object.own_put,varProperty]

theorem assign_script (absent : find key env.locals = none) (strict : Bool) (old value : Value) :
    (globalWrite env key old).assign (.script strict) key value =
      some (globalWrite (globalWrite env key old) key value) := by
  simp only [Env.assign,globalWrite,absent,Object.own_put,varProperty]

theorem script_shadow (absent : find key env.locals = none)
    (fresh : env.target.own key = none) (openForWrite : env.target.extensible = true)
    (strict : Bool) (value : Value) :
    ∃ start finish,
      env.declare (.script strict) key .variable = some start ∧
      start.read (.script strict) key = some .undef ∧
      start.target.own key = some (varProperty .undef) ∧
      start.assign (.script strict) key value = some finish ∧
      finish.read (.script strict) key = some value ∧
      finish.target.own key = some (varProperty value) ∧
      finish.target.prototype = env.target.prototype ∧
      ∀ other, other ≠ key → finish.target.own other = env.target.own other := by
  let start := globalWrite env key .undef
  refine ⟨start,globalWrite start key value,declare_script absent fresh openForWrite strict,
    read_script absent ..,Object.own_put ..,assign_script absent ..,
    read_script (env := start) absent strict value,Object.own_put ..,rfl,?_⟩
  intro q ne
  exact (Object.own_put_other _ ne _).trans (Object.own_put_other _ ne _)

theorem own_operations {S : Type} {h : Heap S} {globalId : ObjectId} {o : Object}
    (call : Calls S) (hit : h.node globalId = some o) (old : Value)
    (slot : o.own key = some (varProperty old)) (value : Value) :
    Get call h globalId key (.object globalId) 1 (.normal old,h) ∧
    Set call h globalId key value (.object globalId) 1
      (.normal true,h.setNode globalId (o.put key (varProperty value))) := by
  have found : Search h globalId key 1 (some ⟨globalId,varProperty old⟩) := .own hit slot
  exact ⟨⟨_,found,.data⟩,⟨_,found,.data (.replace hit slot)⟩⟩

-- Same identifier and initializer under either parse goal. A module
-- declaration cannot invoke a getter or setter on an outer prototype.
theorem proto_goals (o : Object) (fresh : o.own Prototypes.legacyKey = none)
    (ext : o.extensible = true) (strict : Bool) (value : Value) :
    let env : Env := ⟨o,[]⟩
    let k := Prototypes.legacyKey
    ∃ s t m n, env.declare (.script strict) k .variable = some s ∧
      s.assign (.script strict) k value = some t ∧
      env.declare .module k .variable = some m ∧ m.assign .module k value = some n ∧
      t.read (.script strict) k = n.read .module k ∧ n.read .module k = some value ∧
      t.target.own k = some (varProperty value) ∧ n.target.own k = none ∧
      t.target.prototype = o.prototype ∧ n.target = o := by
  let env : Env := ⟨o,[]⟩
  obtain ⟨s,t,decl,_,_,write,read,slot,proto,_⟩ :=
    script_shadow (env := env) rfl fresh ext strict value
  obtain ⟨m,n,create,_,_,update,get,unchanged,_⟩ :=
    module_shadow (env := env) (key := Prototypes.legacyKey) rfl value
  exact ⟨s,t,m,n,decl,write,create,update,read.trans get.symm,get,slot,
    by rw [unchanged]; exact fresh,proto,unchanged⟩

end JsProof.Objects.TopLevel
