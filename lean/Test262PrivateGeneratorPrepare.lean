import Test262PrivateGeneratorInstall

/-!
Public methods, private methods and public accessor names are disjoint
where they share the same descriptor table. No initializer observes the
order of closure allocation. All private methods precede the construction.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateGenerator
open Values Objects

def Subject.start (s : Subject) : Option World := do
  guard (s.members.valid && s.decl.checked)
  let fields ← Fields.resolveAll [] s.members.fields
  let (.normal (),h) ← Classes.declare (applyCode 1) empty s.decl | none
  let cls ← lookup s.cls h.extra.classes
  let methods ← installAll (installMethod cls.ctor) {heap := h} s.members.methods
  let getters ← installAll (installGetter cls.ctor) methods s.members.getters
  let final ← Fields.instantiate [] s.cls getters.heap fields (some s.instanceName)
  return ⟨getters.table,final⟩

def Subject.Ready (s : Subject) (w : World) : Prop :=
  s.members.valid = true ∧ s.decl.checked = true ∧
    ∃ fields h cls methods getters,
      Fields.Resolution [] s.members.fields fields ∧
      Classes.declare (applyCode 1) empty s.decl = some (.normal (),h) ∧
      lookup s.cls h.extra.classes = some cls ∧
      InstalledAll (installMethod cls.ctor) {heap := h} s.members.methods methods ∧
      InstalledAll (installGetter cls.ctor) methods s.members.getters getters ∧
      Fields.Instantiated [] s.cls getters.heap fields (some s.instanceName) w.heap ∧
      w.table = getters.table

theorem Subject.ready {s : Subject} {w} (ok : s.start = some w) : s.Ready w := by
  rw [start] at ok
  cases good : s.members.valid && s.decl.checked with
  | false => rw [good] at ok; cases ok
  | true =>
    rw [good] at ok
    rw [Bool.and_eq_true] at good
    obtain ⟨_,_,ok⟩ := Fields.splitBind ok
    obtain ⟨fields,keys,ok⟩ := Fields.splitBind ok
    obtain ⟨⟨result,h⟩,made,ok⟩ := Fields.splitBind ok
    cases result with
    | typeError | throwValue => cases ok
    | normal result =>
      cases result
      change (do
        let cls ← lookup s.cls h.extra.classes
        let methods ← installAll (installMethod cls.ctor) {heap := h} s.members.methods
        let getters ← installAll (installGetter cls.ctor) methods s.members.getters
        let final ← Fields.instantiate [] s.cls getters.heap fields (some s.instanceName)
        return World.mk getters.table final) = some w at ok
      obtain ⟨cls,found,ok⟩ := Fields.splitBind ok
      obtain ⟨methods,installed,ok⟩ := Fields.splitBind ok
      obtain ⟨getters,accessors,ok⟩ := Fields.splitBind ok
      obtain ⟨final,created,ok⟩ := Fields.splitBind ok
      cases ok
      exact ⟨good.1,good.2,_,_,_,_,_,Fields.resolution keys,made,found,
        installed_all installed,installed_all accessors,Fields.instantiated created,rfl⟩

/-- The call convention here is specific to accessor closures whose body
    evaluates a private method reference and returns the function object. -/
def dispatch (table : Table) : Calls Memory := fun getter receiver args h =>
  match lookup getter table.getters,receiver,args with
  | some capture,.object target,[] =>
    match findSlot h ⟨target,capture.owner,capture.label⟩ with
    | some (.method fn) => (.normal (.object fn),h)
    | _ => (.typeError,h)
  | _,_,_ => (.typeError,h)

theorem other_receiver {h : Store} {table : Table} {getter capture receiver}
    (hit : lookup getter table.getters = some capture)
    (miss : findSlot h ⟨receiver,capture.owner,capture.label⟩ = none) :
    dispatch table getter (.object receiver) [] h = (.typeError,h) := by
  simp only [dispatch,hit,miss]

theorem branded {h : Store} {table : Table} {getter capture receiver fn}
    (hit : lookup getter table.getters = some capture)
    (method : findSlot h ⟨receiver,capture.owner,capture.label⟩ = some (.method fn)) :
    dispatch table getter (.object receiver) [] h = (.normal (.object fn),h) := by
  simp only [dispatch,hit,method]

def select (w : World) (receiver : ObjectId) (name : String) : Option ObjectId := do
  let key ← nameKey name
  let o ← w.heap.node receiver
  let .accessor (some getter) none false true ← o.own key | none
  let capture ← lookup getter w.table.getters
  let .method fn ← findSlot w.heap ⟨receiver,capture.owner,capture.label⟩ | none
  guard (lookup fn w.table.methods = some capture)
  return fn

def Selected (w : World) (receiver : ObjectId) (name : String) (fn : ObjectId) : Prop :=
  ∃ key getter capture o, nameKey name = some key ∧
    w.heap.node receiver = some o ∧ o.own key = some (.accessor (some getter) none false true) ∧
    lookup getter w.table.getters = some capture ∧ lookup fn w.table.methods = some capture ∧
    findSlot w.heap ⟨receiver,capture.owner,capture.label⟩ = some (.method fn) ∧
    Get (dispatch w.table) w.heap receiver key (.object receiver) 1
      (.normal (.object fn),w.heap)

theorem selected {w receiver name fn} (ok : select w receiver name = some fn) :
    Selected w receiver name fn := by
  rw [select] at ok
  obtain ⟨key,label,ok⟩ := Fields.splitBind ok
  obtain ⟨o,node,ok⟩ := Fields.splitBind ok
  obtain ⟨d,property,ok⟩ := Fields.splitBind ok
  cases d with
  | data => cases ok
  | accessor getter setter e c =>
    cases getter with
    | none => cases ok
    | some getter =>
      cases setter with
      | some => cases ok
      | none =>
        cases e with
        | true => cases ok
        | false =>
          cases c with
          | false => cases ok
          | true =>
            change (do
              let capture ← lookup getter w.table.getters
              let .method item ← findSlot w.heap ⟨receiver,capture.owner,capture.label⟩ | none
              guard (lookup item w.table.methods = some capture)
              return item) = some fn at ok
            obtain ⟨capture,found,ok⟩ := Fields.splitBind ok
            obtain ⟨slot,held,ok⟩ := Fields.splitBind ok
            cases slot with
            | field | getter | setter | accessor => cases ok
            | method item =>
              change (do guard (lookup item w.table.methods = some capture)
                         return item) = some fn at ok
              by_cases hit : lookup item w.table.methods = some capture
              · obtain ⟨_,_,done⟩ := Fields.splitBind ok
                cases done
                refine ⟨_,_,_,_,label,node,property,found,hit,held,?_⟩
                apply get_iff.mpr
                rw [Objects.get,search,node]
                simp only [property]
                exact congrArg some (branded found held)
              · obtain ⟨_,bad,_⟩ := Fields.splitBind ok
                change guard (lookup item w.table.methods = some capture) = some _ at bad
                simp only [guard,ite_eq_right hit] at bad
                cases bad

theorem getter_wrong_brand {w : World} {receiver other : ObjectId} {name fn}
    (ok : select w receiver name = some fn)
    (wrong : ∀ capture : Capture,
      findSlot w.heap ⟨other,capture.owner,capture.label⟩ = none) :
    ∃ key, nameKey name = some key ∧
      Objects.get (dispatch w.table) w.heap receiver key (.object other) 1 =
      some (.typeError,w.heap) := by
  obtain ⟨key,getter,capture,o,label,node,own,found,_,_,_⟩ := selected ok
  refine ⟨key,label,?_⟩
  rw [Objects.get,search,node]
  simp only [own]
  exact congrArg some (other_receiver found (wrong capture))

end JsProof.Test262.Classes.PrivateGenerator
