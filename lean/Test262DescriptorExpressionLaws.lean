import Test262DescriptorExec

/-! A successful built-in application evaluates all operands in their
own intermediate heaps. In particular, the target and the property key value
are fixed before an effectful attributes expression runs. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8000

namespace JsProof.Test262.DescriptorScripts
open Objects Values

variable {h t : Store} {e : Expr} {x : V}

private def bindValue (part : Option (Outcome State V)) (k : V → Store → Option (Outcome State V)) :=
  part.bind fun result => result.bind k

private theorem bindValue_iff {part : Option (Outcome State V)}
    {k : V → Store → Option (Outcome State V)} :
    bindValue part k = some (.normal x,t) ↔
      ∃ v mid, part = some (.normal v,mid) ∧ k v mid = some (.normal x,t) := by
  constructor
  · intro success
    obtain ⟨⟨c,mid⟩,eq,run⟩ := Assign.bind_some_iff.mp success
    cases c with
    | normal v => exact ⟨v,mid,eq,run⟩
    | _ => cases run
  · rintro ⟨v,mid,rfl,run⟩
    exact run

theorem checkValue_iff :
    checkValue h e = some (x,t) ↔ eval h e = some (.normal x,t) := by
  unfold checkValue
  cases eq : eval h e with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
  | some pair =>
    obtain ⟨c,u⟩ := pair
    cases c with
    | normal => exact ⟨fun ok => by cases ok; rfl,fun ok => by cases ok; rfl⟩
    | _ => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩

theorem field_iff {prior rhs : Expr} {name : Text} :
    eval h (.field prior name rhs) = some (.normal x,t) ↔
    ∃ obj a value b, eval h prior = some (.normal obj,a) ∧
      eval a rhs = some (.normal value,b) ∧ extendLiteral b obj name value = some (.normal x,t) := by
  rw [eval]
  change bindValue (eval h prior)
    (fun obj a => bindValue (eval a rhs) (fun value b => extendLiteral b obj name value)) = _ ↔ _
  constructor
  · intro ok
    obtain ⟨obj,a,first,rest⟩ := bindValue_iff.mp ok
    obtain ⟨v,b,rhs,finish⟩ := bindValue_iff.mp rest
    exact ⟨obj,a,v,b,first,rhs,finish⟩
  · rintro ⟨obj,a,v,b,first,rhs,finish⟩
    exact bindValue_iff.mpr ⟨obj,a,first,bindValue_iff.mpr ⟨v,b,rhs,finish⟩⟩

theorem member_iff {obj key : Expr} :
    eval h (.member obj key) = some (.normal x,t) ↔
    ∃ target a k b, eval h obj = some (.normal target,a) ∧
      eval a key = some (.normal k,b) ∧ readValue b target k = some (.normal x,t) := by
  rw [eval]
  change bindValue (eval h obj)
    (fun target a => bindValue (eval a key) (fun k b => readValue b target k)) = _ ↔ _
  constructor
  · intro ok
    obtain ⟨target,a,first,rest⟩ := bindValue_iff.mp ok
    obtain ⟨k,b,index,finish⟩ := bindValue_iff.mp rest
    exact ⟨target,a,k,b,first,index,finish⟩
  · rintro ⟨target,a,k,b,first,index,finish⟩
    exact bindValue_iff.mpr ⟨target,a,first,bindValue_iff.mpr ⟨k,b,index,finish⟩⟩

/- The property reference captures a value, not its string spelling. The
   key conversion sees the heap produced by the right-hand expression. -/
theorem write_iff {strict : Bool} {obj key rhs : Expr} :
    perform strict h (.write obj key rhs) = some (.normal x,t) ↔
    ∃ target a k b value c property,
      eval h obj = some (.normal target,a) ∧ eval a key = some (.normal k,b) ∧
      eval b rhs = some (.normal value,c) ∧ propertyKey c k = some property ∧
      assign strict c target property value = some (.normal x,t) := by
  change bindValue (eval h obj)
    (fun target a => bindValue (eval a key) (fun k b => bindValue (eval b rhs)
      (fun value c => (propertyKey c k).bind
        (fun property => assign strict c target property value)))) = _ ↔ _
  constructor
  · intro ok
    obtain ⟨target,a,first,next⟩ := bindValue_iff.mp ok
    obtain ⟨k,b,index,rest⟩ := bindValue_iff.mp next
    obtain ⟨value,c,right,last⟩ := bindValue_iff.mp rest
    obtain ⟨property,convert,store⟩ := Assign.bind_some_iff.mp last
    exact ⟨target,a,k,b,value,c,property,first,index,right,convert,store⟩
  · rintro ⟨target,a,k,b,value,c,property,first,index,right,convert,store⟩
    exact bindValue_iff.mpr ⟨target,a,first,bindValue_iff.mpr ⟨k,b,index,
      bindValue_iff.mpr ⟨value,c,right,Assign.bind_some_iff.mpr ⟨property,convert,store⟩⟩⟩⟩

theorem write_rhs_error {strict : Bool} {obj key rhs : Expr} {a b : Store} {target k : V}
    (first : eval h obj = some (.normal target,a))
    (index : eval a key = some (.normal k,b))
    (right : eval b rhs = some (.typeError,t)) :
    perform strict h (.write obj key rhs) = some (.typeError,t) := by
  rw [perform,first]
  change (do
    let ix ← eval a key
    ix.bind (fun v u => do
      let r ← eval u rhs
      r.bind (fun value s => do assign strict s target (← propertyKey s v) value))) = _
  rw [index]
  change (do
    let r ← eval b rhs
    r.bind (fun value s => do assign strict s target (← propertyKey s k) value)) = _
  rw [right]
  rfl

theorem delete_iff {strict : Bool} {obj key : Expr} :
    perform strict h (.delete obj key) = some (.normal x,t) ↔
    ∃ target a k b property,
      eval h obj = some (.normal target,a) ∧ eval a key = some (.normal k,b) ∧
      propertyKey b k = some property ∧ erase strict b target property = some (.normal x,t) := by
  change bindValue (eval h obj)
    (fun target a => bindValue (eval a key)
      (fun k b => (propertyKey b k).bind (fun p => erase strict b target p))) = _ ↔ _
  constructor
  · intro ok
    obtain ⟨target,a,first,next⟩ := bindValue_iff.mp ok
    obtain ⟨k,b,index,last⟩ := bindValue_iff.mp next
    obtain ⟨property,convert,store⟩ := Assign.bind_some_iff.mp last
    exact ⟨target,a,k,b,property,first,index,convert,store⟩
  · rintro ⟨target,a,k,b,property,first,index,convert,store⟩
    exact bindValue_iff.mpr ⟨target,a,first,bindValue_iff.mpr ⟨k,b,index,
      Assign.bind_some_iff.mpr ⟨property,convert,store⟩⟩⟩

theorem operation_iff {obj key attrs : Expr} {op : Op} :
    eval h (.apply op obj key attrs) = some (.normal x,t) ↔
    ∃ target a k b desc c, eval h obj = some (.normal target,a) ∧
      eval a key = some (.normal k,b) ∧ eval b attrs = some (.normal desc,c) ∧
      operation c target k desc op = some (.normal x,t) := by
  rw [eval]
  change bindValue (eval h obj)
    (fun target a => bindValue (eval a key) (fun k b =>
      bindValue (eval b attrs) (fun desc c => operation c target k desc op))) = _ ↔ _
  constructor
  · intro ok
    obtain ⟨target,a,first,rest⟩ := bindValue_iff.mp ok
    obtain ⟨k,b,index,rest⟩ := bindValue_iff.mp rest
    obtain ⟨desc,c,attributes,finish⟩ := bindValue_iff.mp rest
    exact ⟨target,a,k,b,desc,c,first,index,attributes,finish⟩
  · rintro ⟨target,a,k,b,desc,c,first,index,attributes,finish⟩
    exact bindValue_iff.mpr ⟨target,a,first,bindValue_iff.mpr ⟨k,b,index,
      bindValue_iff.mpr ⟨desc,c,attributes,finish⟩⟩⟩

theorem strict_rejection {v value : V} {i : ObjectId} {k : Key}
    (target : receiver h v = some i) (reject : writeMember h i k value = some (.normal false,t)) :
    assign true h v k value = some (.typeError,t) ∧
    assign false h v k value = some (.normal value,t) := by
  unfold assign
  rw [target]
  constructor <;> exact Assign.bind_some_iff.mpr ⟨i,rfl,Assign.bind_some_iff.mpr ⟨_,reject,rfl⟩⟩

theorem bad_call {f : ObjectId} {v : V} {args : List V}
    (unsupported : (functionAt h f).bind (runBodyAt h v args) = none) :
    (invoke f v args h).2.extra.invalid = true := by
  rw [invoke,unsupported]

end JsProof.Test262.DescriptorScripts
