import Test262JoinExec

/-! The source call resolves to the original method object. Ordered
argument evaluation precedes the execution relation for that method.
Every normal join result is a representable string built from the
complete sequence of indexed reads. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.JoinScripts
open Objects Values

abbrev algorithm := ops (convert NumberText.render)
abbrev dispatcher := dispatch (convert NumberText.render)

def asValue (s : Text) : V := .primitive (.text s)

def Builtin (h : Realm) (receiver : V) (args : List V) (result : Outcome State V) :
    Method → Prop
  | .join => ∃ out work,
      ArrayJoin.Executes algorithm h receiver (args.head?.getD .undef) out work ∧
      work ≤ budget ∧ Outcome.map asValue out = result
  | .stringify => ArrayJoin.Stringifies dispatcher h receiver result

variable {h t u : Realm} {i : ObjectId} {c : Call} {r : Request} {x : V}
  {result : Outcome State V} {args : List V} {m : Method}

theorem print_roundtrip {n : Number} {s : Text}
    (ok : pureText NumberText.render h (.primitive (.number n)) = some (.normal s,t)) :
    h = t ∧ NumberText.spelling n = s ∧
      NumericText.toNumber s = some (NumberText.canonical n) := by
  obtain ⟨_,printed,equal⟩ := Assign.bind_some_iff.mp ok
  cases equal
  exact ⟨rfl,NumberText.render_iff.mp printed⟩

theorem ordinary_string (allowed : ordinary h i = true) :
    renderObject NumberText.render h i = some resultText ↔
      ∃ reply, Conversion.Ordinary SearchEffects.conversion h i .string reply ∧
        Outcome.bind reply (fun v next => pureText NumberText.render next v) = some resultText := by
  rw [renderObject,ite_eq_left allowed,Assign.bind_some_iff]
  constructor
  · rintro ⟨reply,ok,done⟩
    exact ⟨reply,Conversion.ordinary_iff.mp ok,done⟩
  · rintro ⟨reply,ok,done⟩
    exact ⟨reply,ok.run,done⟩

theorem default_method (boxed : ArraySearch.toObject base h x = some (.normal i,t))
    (found : base.get t i ArrayJoin.joinKey = some (.normal (.object Method.join.slot),u))
    (active : callable u (.object Method.join.slot) = true) :
    invoke NumberText.render h x args .stringify =
      invoke NumberText.render u (.object i) [] .join := by
  change ArrayJoin.stringify dispatcher h x = _
  rw [ArrayJoin.selected (ops := dispatcher) boxed found active]
  rfl

theorem fallback_tag (boxed : ArraySearch.toObject base h x = some (.normal i,t))
    (found : base.get t i ArrayJoin.joinKey = some (.normal f,u))
    (noncallable : callable u f = false) :
    invoke NumberText.render h x args .stringify = some (.normal (tag u (.object i)),u) := by
  rw [invoke,ArrayJoin.fallback (ops := dispatcher) boxed found noncallable]
  rfl

theorem builtin_iff : invoke NumberText.render h x args m = some result ↔
    Builtin h x args result m := by
  cases m with
  | stringify => exact ArrayJoin.stringify_iff
  | join =>
    constructor
    · intro ok
      obtain ⟨out,done,equal⟩ := Assign.map_some ok
      obtain ⟨work,steps,cost⟩ := ArrayJoin.invoke_iff.mp done
      exact ⟨out,work,steps,cost,equal⟩
    · rintro ⟨out,work,steps,cost,rfl⟩
      rw [invoke,join,ArrayJoin.invoke_iff.mpr ⟨work,steps,cost⟩]
      rfl

theorem Builtin.joined (ok : Builtin h receiver args (.normal x,t) .join) :
    ∃ p start units s,
      ArrayJoin.prepare algorithm h receiver (args.head?.getD .undef) = some (.normal p,start) ∧
      ArrayJoin.Picks algorithm p.source start 0 units t ∧ units.length = p.length ∧
      p.length ≤ budget ∧ s = ArrayJoin.render p.separator 0 [] units ∧
      Text.Representable s ∧ x = asValue s := by
  obtain ⟨⟨answer,after⟩,work,ran,room,eq⟩ := ok
  cases answer with
  | typeError | throwValue => cases eq
  | normal s =>
    cases eq
    obtain ⟨p,start,units,prep,picks,count,cost,built⟩ := ArrayJoin.normal_result ran
    rw [cost] at room
    exact ⟨p,start,units,s,prep,picks,count,room,built,ArrayJoin.ValidText.returned (valid _) ran,rfl⟩

def Invoked (h : Realm) (c : Call) (result : Outcome State V) : Prop :=
  ∃ r start, c.request h = some (r,start) ∧ Builtin start r.receiver r.args result c.method

theorem call_iff (h : Realm) (c : Call) (result : Outcome State V) :
    c.eval h = some result ↔ Invoked h c result := by
  rw [Call.eval,Assign.bind_some_iff]
  constructor
  · rintro ⟨⟨req,start⟩,ready,done⟩
    exact ⟨req,start,ready,builtin_iff.mp done⟩
  · rintro ⟨req,start,ready,steps⟩
    exact ⟨_,ready,builtin_iff.mpr steps⟩

theorem Invoked.deterministic {a b : Outcome State V}
    (left : Invoked h c a) (right : Invoked h c b) : a = b :=
  Option.some.inj (((call_iff _ _ _).mpr left).symm.trans ((call_iff _ _ _).mpr right))

private theorem guarded {P : Prop} [Decidable P] {x : Unit}
    (ok : (guard P : Option Unit) = some x) : P := by
  by_cases yes : P
  · exact yes
  · unfold guard at ok
    rw [ite_eq_right yes] at ok
    cases ok

theorem ordered (ok : c.request h = some (r,t)) :
    ∃ i holder acquired receiver before args,
      c.holder.eval h = some (.object i,holder) ∧
      Get SearchEffects.total holder i c.method.key (.object i) holder.nodes.length
        (.normal (.object c.method.slot),acquired) ∧
      c.receiver acquired i = some (receiver,before) ∧
      SearchEffects.evalList Input.eval before c.args = some (args,t) ∧
      r = ⟨receiver,args⟩ := by
  unfold Call.request at ok
  obtain ⟨⟨v,holder⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | object id =>
    obtain ⟨⟨result,acquired⟩,read,after⟩ := Assign.bind_some_iff.mp rest
    cases result with
    | normal target =>
      cases target with
      | object fn =>
        obtain ⟨_,same,tail⟩ := Assign.bind_some_iff.mp after
        have eq : fn = c.method.slot := guarded same
        subst fn
        obtain ⟨⟨receiver,before⟩,seen,more⟩ := Assign.bind_some_iff.mp tail
        obtain ⟨⟨args,final⟩,evaluated,done⟩ := Assign.bind_some_iff.mp more
        cases done
        exact ⟨id,holder,acquired,receiver,before,args,first,SearchEffects.get_sound read,
          seen,evaluated,rfl⟩
      | _ => cases after
    | _ => cases after
  | _ => cases rest

theorem normal_iff (h : Realm) (c : Call) (v : V) (t : Realm) :
    normal h c = some (v,t) ↔ Invoked h c (.normal v,t) := by
  rw [← call_iff,normal]
  cases reply : c.eval h with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
  | some pair =>
    obtain ⟨out,final⟩ := pair
    cases out with
    | normal => exact ⟨fun ok => (by cases ok; rfl),fun ok => (by cases ok; rfl)⟩
    | _ => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩

end JsProof.Test262.JoinScripts
