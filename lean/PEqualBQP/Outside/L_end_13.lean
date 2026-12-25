import PEqualBQP.Defs

namespace PEqualBQP.Outside.L_end_13

namespace PairMod
open List (length_append length_cons length_nil length_replicate length_reverse flatMap_cons flatMap_nil singleton_append append_assoc append_nil cons_append map_cons map_nil map_append reverse_cons reverse_reverse nil_append)
open PEqualBQP.UniformLanguages Turing
namespace Lang
private abbrev Env:=List ℕ
private def read(i:ℕ) (v:Env):ℕ:=v[i]?.getD 0
private inductive Num:(Env→ℕ)→Prop
 | const (a:ℕ):Num (fun _=>a)
 | var (i:ℕ):Num (read i)
 | add {f g}:Num f→Num g→Num (fun v=>f v+g v)
 | sub {f g}:Num f→Num g→Num (fun v=>f v-g v)
 | mul {f g}:Num f→Num g→Num (fun v=>f v*g v)
private inductive Print:(Env→Word)→Prop
 | fieldOf {f}:Num f→Print (fun v=>field (f v))
 | nil:Print (fun _=>[])
 | append {f g}:Print f→Print g→Print (fun v=>f v++g v)
end Lang
namespace Lang
private theorem Num.pow{f} (hf:Num f) (k:ℕ):Num (fun v=>f v^k):=by
 induction k with
 | zero=>simpa using (Num.const 1)
 | succ k ih=>simp only[pow_succ]; exact ih.mul hf
end Lang
namespace CB
private abbrev Cfg(s:ℕ):=TM0.Cfg (Option Bool) (Fin (s+1))
private abbrev tick{s:ℕ} (M:Machine s) (v:Option (Cfg s)):=v.bind (TM0.step M)
private def clearFrom(T:Tape (Option Bool)) (n:ℕ):Prop:=
 ∀i:ℕ,n≤ i→T.nth (i:ℤ)=none
private theorem advance{s:ℕ}(M:Machine s)(u v:Cfg s)(n:ℕ)
  (h:TM0.step M u=some v) (hc:clearFrom u.Tape n):
  clearFrom v.Tape (n+1):=by
 simp only[TM0.step,Option.map_eq_some_iff] at h
 rcases h with ⟨⟨r,act⟩,hm,rfl⟩
 intro i hi
 cases act with
 | write a=>
  change (u.Tape.write a).nth (i:ℤ)=none
  rw[Tape.write_nth,ite_eq_right (by omega)]
  exact hc i (by omega)
 | move d=>
  change (u.Tape.move d).nth (i:ℤ)=none
  cases d with
  | left=>
   rw[Tape.move_left_nth,show (i:ℤ)-1=((i-1:ℕ):ℤ) by omega]
   exact hc _ (by omega)
  | right=>
   rw[Tape.move_right_nth,show (i:ℤ)+1=((i+1:ℕ):ℤ) by omega]
   exact hc _ (by omega)
private theorem emptyArea{s:ℕ}(M:Machine s)(w:Word)(k:ℕ)(z:Cfg s)
  (h:(tick M)^[k] (some (TM0.init (w.map some)))=some z):
  clearFrom z.Tape (w.length+k):=by
 induction k generalizing z with
 | zero=>
  simp only[Function.iterate_zero_apply,Option.some.injEq] at h
  subst z
  intro i hi
  change (Tape.mk' (ListBlank.mk []) (ListBlank.mk (w.map some))).nth (i:ℤ)=none
  rw[Tape.mk'_nth_nat,ListBlank.nth_mk]
  exact List.getI_eq_default _ (by simpa using hi)
 | succ k ih=>
  rw[Function.iterate_succ_apply'] at h
  cases ht:(tick M)^[k] (some (TM0.init (w.map some))) with
  | none=>
   rw[ht] at h
   change (none:Option (Cfg s))=some z at h
   cases h
  | some u=>
   rw[ht] at h
   exact advance M u z (w.length+k) h (ih u ht)
private theorem output_bound{s:ℕ}(M:Machine s)(w v:Word)(t:ℕ)
  (h:OutputsWithin M w v t):v.length≤w.length+t:=by
 rcases h with ⟨z,⟨⟨⟨k,he⟩,hle⟩⟩,_,hr⟩
 change k≤t at hle
 by_contra! hgt
 have hm:w.length+t<(v.map some).length:=by simpa using hgt
 have hb:=emptyArea M w k z he (w.length+t) (by omega)
 rw[←Tape.right₀_nth,hr,ListBlank.nth_mk,List.getI_eq_getElem _ hm,
   List.getElem_map] at hb
 cases hb
private theorem bump(n c k:ℕ):n+c*(n+1)^k+1≤(c+1)*(n+1)^(k+1):=by
 have hp:1≤(n+1)^k:=Nat.one_le_pow _ _ (by omega)
 have h1:(n+1)^k≤(n+1)^(k+1):=by
  rw[pow_succ]
  exact Nat.le_mul_of_pos_right _ (by omega)
 have h2:n+1≤(n+1)^(k+1):=by
  rw[pow_succ]
  exact Nat.le_mul_of_pos_left _ hp
 have h3:=Nat.mul_le_mul_left c h1
 rw[Nat.add_mul,one_mul]
 omega
end CB
namespace BindTM
private abbrev Cfg(s:ℕ):=TM0.Cfg (Option Bool) (Fin (s+1))
private abbrev tick{s:ℕ} (M:Machine s) (v:Option (Cfg s)):=v.bind (TM0.step M)
private def inl{s:ℕ} (r:ℕ) (q:Fin (s+1)):Fin (s+r+1+1):=⟨q.val,by omega⟩
private def inr(s:ℕ) {r:ℕ} (q:Fin (r+1)):Fin (s+r+1+1):=⟨s+1+q.val,by omega⟩
private def liftC{a b:ℕ} (f:Fin (a+1)→Fin (b+1)) (z:Cfg a):Cfg b:=⟨f z.q,z.Tape⟩
private def join{s r:ℕ} (M:Machine s) (N:Machine r):Machine (s+r+1):=fun q a=>
 if h:q.val<s+1 then
  match M ⟨q.val,h⟩ a with
  | some (j,u)=>some (inl r j,u)
  | none=>some (inr s (0:Fin (r+1)),.write a)
 else (N ⟨q.val-(s+1),by omega⟩ a).map (fun ju=>(inr s ju.1,ju.2))
private theorem sim{a b:ℕ}(M:Machine a)(P:Machine b)(f:Fin (a+1)→Fin (b+1))
  (h:∀q c j u,M q c=some (j,u)→P (f q) c=some (f j,u))
  (x y:Cfg a) (k:ℕ) (he:(tick M)^[k] (some x)=some y):
  (tick P)^[k] (some (liftC f x))=some (liftC f y):=by
 induction k generalizing y with
 | zero=>
  simp only[Function.iterate_zero_apply,Option.some.injEq] at he ⊢
  rw[he]
 | succ k ih=>
  rw[Function.iterate_succ_apply'] at he ⊢
  cases hw:(tick M)^[k] (some x) with
  | none=>rw[hw] at he; change (none:Option (Cfg a))=some y at he; cases he
  | some z=>
   rw[hw] at he
   rw[ih z hw]
   change TM0.step M z=some y at he
   simp only[TM0.step,Option.map_eq_some_iff] at he
   rcases he with ⟨⟨j,u⟩,hh,rfl⟩
   change (P (f z.q) z.Tape.head).map _=_
   rw[h _ _ _ _ hh]
   cases u <;> rfl
private theorem left_sim{s r:ℕ}(M:Machine s)(N:Machine r) (q c j u)
  (h:M q c=some (j,u)):join M N (inl r q) c=some (inl r j,u):=by
 simp[join,inl,q.isLt,h]
private theorem right_step{s r:ℕ}(M:Machine s)(N:Machine r)(q:Fin (r+1)) (c):
  join M N (inr s q) c=(N q c).map (fun ju=>(inr s ju.1,ju.2)):=by
 have ha:¬(inr s q).val<s+1:=by simp only[inr]; omega
 simp only[join,dite_eq_right ha]
 have hq:(⟨(inr s q).val-(s+1),by simp only[inr]; omega⟩:Fin (r+1))=q:=by
  apply Fin.ext
  simp only[inr]
  omega
 rw[hq]
private def Clean{s:ℕ} (M:Machine s) (x y:Word) (t:ℕ):Prop:=
 ∃(k:ℕ) (z:Cfg s),k≤t∧(tick M)^[k] (some (TM0.init (x.map some)))=some z∧
  TM0.step M z=none∧z.Tape=Tape.mk₁ (y.map some)
private theorem transport{s r:ℕ}(M:Machine s)(N:Machine r)(x y:Word)(i j t l:ℕ)
  (h:Clean M x y i) (v:Cfg r) (hl:l≤j)
  (hr:(tick N)^[l] (some (TM0.init (y.map some)))=some v)
  (hn:TM0.step N v=none) (ht:j+(i+1)≤t):
  ∃k,k≤t∧(tick (join M N))^[k] (some (TM0.init (x.map some)))=
   some (liftC (inr s) v)∧TM0.step (join M N) (liftC (inr s) v)=none:=by
 obtain ⟨k,u,hk,he,hh,hy⟩:=h
 have h1:=sim M (join M N) (inl r) (left_sim M N) _ _ _ he
 have h2:tick (join M N) (some (liftC (inl r) u))=
   some (liftC (inr s) (TM0.init (y.map some):Cfg r)):=by
  have hu:M u.q u.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hh
  have hw:join M N (inl r u.q) u.Tape.head=
    some (inr s (0:Fin (r+1)),.write u.Tape.head):=by
   simp[join,inl,u.q.isLt,hu]
  change (join M N (inl r u.q) u.Tape.head).map _=_
  rw[hw]
  change some (⟨inr s (0:Fin (r+1)),u.Tape.write u.Tape.head⟩:Cfg (s+r+1))=_
  rw[Tape.write_self,hy]
  rfl
 have h3:=sim N (join M N) (inr s) (by
  intro q c a d hstep
  rw[right_step,hstep]
  rfl) (TM0.init (y.map some)) v l hr
 have htime:l+(k+1)≤t:=by omega
 refine ⟨l+(k+1),htime,?_,?_⟩
 ·change (tick (join M N))^[l+(k+1)] (some (liftC (inl r) (TM0.init (x.map some):Cfg s)))=_
  rw[Function.iterate_add_apply,Function.iterate_succ_apply' _ k,h1,h2,h3]
 ·have hnv:N v.q v.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hn
  change (join M N (inr s v.q) v.Tape.head).map _=none
  rw[right_step,hnv]
  rfl
private theorem bind_clean{s r:ℕ}(M:Machine s)(N:Machine r)(x y z:Word)(i j t:ℕ)
  (h:Clean M x y i) (g:Clean N y z j) (ht:j+(i+1)≤t):
  Clean (join M N) x z t:=by
 obtain ⟨l,v,hl,hr,hn,hz⟩:=g
 obtain ⟨k,hk,he,hh⟩:=transport M N x y i j t l h v hl hr hn ht
 exact ⟨k,liftC (inr s) v,hk,he,hh,hz⟩
private def PC{ι:Type} (x y:ι→Word):Prop:=
 ∃(s:ℕ) (M:Machine s) (a p:ℕ),∀i,Clean M (x i) (y i) (a*((x i).length+1)^p)
private theorem forget{s:ℕ}{M:Machine s}{x y:Word}{t:ℕ}(h:Clean M x y t):
  OutputsWithin M x y t:=by
 obtain ⟨k,u,hk,he,hh,hy⟩:=h
 refine ⟨u,⟨⟨⟨k,he⟩,hk⟩⟩,hh,?_⟩
 rw[hy]
 exact Tape.mk'_right₀ _ _
private theorem clock{s:ℕ}{M:Machine s}{x y:Word}(a p b q:ℕ)
  (h:Clean M x y (a*(x.length+1)^p)):
  b*(y.length+1)^q+(a*(x.length+1)^p+1)≤
   ((a+1)+b*(a+1)^q)*(x.length+1)^(p+(p+1)*q):=by
 let u:=x.length+1
 have hu:1≤u:=Nat.succ_pos _
 have ha:y.length+1≤(a+1)*u^(p+1):=
  le_trans (Nat.succ_le_succ (CB.output_bound M _ _ _ (forget h)))
   (CB.bump _ a p)
 have hM:a*u^p+1≤(a+1)*u^(p+(p+1)*q):=by
  calc
   _≤(a+1)*u^p:=by
    rw[Nat.add_mul,one_mul]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ hu) _
   _≤_:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (Nat.le_add_right _ _))
 have hN:b*(y.length+1)^q≤(b*(a+1)^q)*u^(p+(p+1)*q):=by
  calc
   _≤b*((a+1)*u^(p+1))^q:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
   _=(b*(a+1)^q)*u^((p+1)*q):=by rw[mul_pow,pow_mul,mul_assoc]
   _≤_:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (Nat.le_add_left _ _))
 rw[Nat.add_mul,Nat.add_comm _ (a*_+1)]
 exact Nat.add_le_add hM hN
private theorem seqC{ι:Type}{x y z:ι→Word}(h:PC x y)(g:PC y z):
  PC x z:=by
 obtain ⟨s,M,a,p,run⟩:=h
 obtain ⟨r,N,b,q,run'⟩:=g
 refine ⟨s+r+1,join M N,(a+1)+b*(a+1)^q,p+(p+1)*q,fun i=>?_⟩
 exact bind_clean M N _ _ _ _ _ _ (run i) (run' i) (clock a p b q (run i))
end BindTM
namespace UG
private inductive Cmd where
 | scan (d:Dir)
 | move (d:Dir)
 | put (b:Bool)
private abbrev Code:=List Cmd
private abbrev Config(s:ℕ):=TM0.Cfg (Option Bool) (Fin (s+1))
private abbrev Store:=Tape (Option Bool)
private def pc(p r:Code):Fin (p.length+1):=⟨p.length-r.length,by omega⟩
private def next{s:ℕ} (q:Fin (s+1)):Fin (s+1):=⟨min (q.val+1) s,by omega⟩
private def machine(p:Code):Machine p.length:=fun q a=>
 match p[q.val]? with
 | none=>none
 | some (.move d)=>some (next q,.move d)
 | some (.put b)=>some (next q,.write (some b))
 | some (.scan d)=>
  match a with
  | some _=>some (q,.move d)
  | none=>some (next q,.write none)
private def cfg(p r:Code) (t:Store):Config p.length:=⟨pc p r,t⟩
private abbrev tick(p:Code) (v:Option (Config p.length)):=v.bind (TM0.step (machine p))
private def runs(p:Code) (r:Code) (t:Store) (r':Code) (t':Store) (k:ℕ):Prop:=
 (tick p)^[k] (some (cfg p r t))=some (cfg p r' t')
private theorem chain{p r r' r'':Code}{t t' t'':Store}{k j:ℕ}
  (h:runs p r t r' t' k) (h':runs p r' t' r'' t'' j):
  runs p r t r'' t'' (j+k):=by
 unfold runs at*
 rw[Function.iterate_add_apply,h,h']
private theorem fetch{p r:Code}{c:Cmd}(h:(c::r)<:+p):
  p[(pc p (c::r)).val]?=some c:=by
 obtain ⟨a,rfl⟩:=h
 have hv:(pc (a++c::r) (c::r)).val=a.length:=by
  simp[pc]
 rw[hv,List.getElem?_append_right (le_refl _)]
 simp
private theorem advance{p r:Code}{c:Cmd}(h:(c::r)<:+p):
  next (pc p (c::r))=pc p r:=by
 have ht:=h.length_le
 rw[length_cons] at ht
 apply Fin.ext
 simp only[pc,next,length_cons]
 omega
private theorem move{p r:Code}{d:Dir}(h:(Cmd.move d::r)<:+p)(t:Store):
  runs p (.move d::r) t r (t.move d) 1:=by
 change (machine p (pc p (.move d::r)) t.head).map _=_
 simp only[machine,fetch h,advance h]
 rfl
private theorem put{p r:Code}{b:Bool}(h:(Cmd.put b::r)<:+p)(t:Store):
  runs p (.put b::r) t r (t.write (some b)) 1:=by
 change (machine p (pc p (.put b::r)) t.head).map _=_
 simp only[machine,fetch h,advance h]
 rfl
private theorem scan_more{p r:Code}{d:Dir}(h:(Cmd.scan d::r)<:+p)
  (t:Store) {b:Bool} (ht:t.head=some b):
  runs p (.scan d::r) t (.scan d::r) (t.move d) 1:=by
 change (machine p (pc p (.scan d::r)) t.head).map _=_
 have hm:machine p (pc p (.scan d::r)) t.head=
   some (pc p (.scan d::r),.move d):=by simp only[machine,fetch h,ht]
 rw[hm]
 rfl
private theorem scan_empty{p r:Code}{d:Dir}(h:(Cmd.scan d::r)<:+p)
  (t:Store) (ht:t.head=none):runs p (.scan d::r) t r t 1:=by
 change (machine p (pc p (.scan d::r)) t.head).map _=_
 have hm:machine p (pc p (.scan d::r)) t.head=
   some (pc p r,.write t.head):=by simp only[machine,fetch h,ht,advance h]
 rw[hm]
 change some (⟨pc p r,t.write t.head⟩:Config p.length)=_
 rw[Tape.write_self]
 rfl
private theorem halt(p:Code) (t:Store):TM0.step (machine p) (cfg p [] t)=none:=by
 simp[TM0.step,machine,cfg,pc]
private def right(l r:Word):Store:=Tape.mk₂ (l.map some) (r.map some)
private def left(l r:Word):Store:=
 ⟨(ListBlank.mk (l.map some)).head,(ListBlank.mk (l.map some)).tail,ListBlank.mk (r.map some)⟩
private theorem turn_left(l r:Word):(right l r).move .left=left l r:=by
 simp only[right,left,Tape.mk₂,Tape.move,Tape.mk',ListBlank.cons_head_tail]
private theorem turn_right(l r:Word):(left l r).move .right=right l r:=by
 rw[←turn_left,Tape.move_left_right]
private theorem scan_right{p r:Code}(h:(Cmd.scan .right::r)<:+p)(l x:Word):
  runs p (.scan .right::r) (right l x) r (right (x.reverse++l) []) (x.length+1):=by
 induction x generalizing l with
 | nil=>exact scan_empty h _ rfl
 | cons b x ih=>
  have hs:runs p (.scan .right::r) (right l (b::x)) (.scan .right::r)
    (right (b::l) x) 1:=scan_more h _ (b:=b) rfl
  simpa only[reverse_cons,append_assoc,singleton_append,length_cons]
   using chain hs (ih (b::l))
private theorem scan_left{p r:Code}(h:(Cmd.scan .left::r)<:+p)(x rgt:Word):
  runs p (.scan .left::r) (left x rgt) r (left [] (x.reverse++rgt)) (x.length+1):=by
 induction x generalizing rgt with
 | nil=>exact scan_empty h _ rfl
 | cons b x ih=>
  have hs:runs p (.scan .left::r) (left (b::x) rgt) (.scan .left::r)
    (left x (b::rgt)) 1:=scan_more h _ (b:=b) rfl
  simpa only[reverse_cons,append_assoc,singleton_append,length_cons]
   using chain hs (ih (b::rgt))
private def emit(d:Dir):Word→Code
 | []=>[]
 | b::xs=>.put b::.move d::emit d xs
private theorem emit_right{p r:Code}(x l:Word)(h:(emit .right x++r)<:+p):
  runs p (emit .right x++r) (right l []) r (right (x.reverse++l) []) (2*x.length):=by
 induction x generalizing l with
 | nil=>rfl
 | cons b x ih=>
  have h1:(Cmd.put b::.move .right::(emit .right x++r))<:+p:=h
  have h2:=(List.suffix_cons _ _).trans h1
  have h3:=(List.suffix_cons _ _).trans h2
  have hs:runs p (emit .right (b::x)++r) (right l []) (emit .right x++r)
    (right (b::l) []) (1+1):=chain (put h1 _) (move h2 _)
  simpa only[reverse_cons,append_assoc,singleton_append,length_cons,
   Nat.mul_add,Nat.mul_one] using chain hs (ih (b::l) h3)
private theorem emit_left{p r:Code}(x rgt:Word)(h:(emit .left x++r)<:+p):
  runs p (emit .left x++r) (left [] rgt) r (left [] (x.reverse++rgt)) (2*x.length):=by
 induction x generalizing rgt with
 | nil=>rfl
 | cons b x ih=>
  have h1:(Cmd.put b::.move .left::(emit .left x++r))<:+p:=h
  have h2:=(List.suffix_cons _ _).trans h1
  have h3:=(List.suffix_cons _ _).trans h2
  have hs:runs p (emit .left (b::x)++r) (left [] rgt) (emit .left x++r)
    (left [] (b::rgt)) (1+1):=chain (put h1 _) (move h2 _)
  simpa only[reverse_cons,append_assoc,singleton_append,length_cons,
   Nat.mul_add,Nat.mul_one] using chain hs (ih (b::rgt) h3)
private def wrap(a b:Word):Code:=
 .scan .right::(emit .right b++
  (.move .left::.scan .left::(emit .left a.reverse++[.move .right])))
private theorem wrap_runs(a b x:Word):
  runs (wrap a b) (wrap a b) (right [] x) [] (right [] (a++x++b))
   (2*x.length+2*a.length+3*b.length+4):=by
 let p:=wrap a b
 let last:Code:=[.move .right]
 let lp:=emit .left a.reverse++last
 let back:Code:=.move .left::.scan .left::lp
 let rp:=emit .right b++back
 have h1:(Cmd.scan .right::rp)<:+p:=⟨[],rfl⟩
 have h2:(emit .right b++back)<:+p:=(List.suffix_cons _ _).trans h1
 have h3:(Cmd.move .left::.scan .left::lp)<:+p:=
  (List.suffix_append _ _).trans h2
 have h4:(Cmd.scan .left::lp)<:+p:=(List.suffix_cons _ _).trans h3
 have h5:(emit .left a.reverse++last)<:+p:=(List.suffix_cons _ _).trans h4
 have h6:(Cmd.move .right::[])<:+p:=(List.suffix_append _ _).trans h5
 have s1:=scan_right h1 [] x
 rw[append_nil] at s1
 have s2:=emit_right b x.reverse h2
 rw[←List.reverse_append] at s2
 have s3:=move h3 (right (x++b).reverse [])
 rw[turn_left] at s3
 have s4:=scan_left h4 (x++b).reverse []
 rw[reverse_reverse,append_nil,length_reverse,length_append] at s4
 have s5:=emit_left a.reverse (x++b) h5
 rw[reverse_reverse,←append_assoc,length_reverse] at s5
 have s6:=move h6 (left [] (a++x++b))
 rw[turn_right] at s6
 have h:=chain (chain (chain (chain (chain s1 s2) s3) s4) s5) s6
 convert h using 1
 ·rfl
 ·omega
end UG
namespace CG
private theorem clean_wrap{ι:Type}(x:ι→Word)(a b:Word):
  BindTM.PC x (fun i=>a++x i++b):=by
 let p:=UG.wrap a b
 refine ⟨p.length,UG.machine p,2*a.length+3*b.length+4,1,fun i=>?_⟩
 have h0:UG.cfg p p (UG.right [] (x i))=TM0.init ((x i).map some):=by
  have hz:UG.pc p p=0:=by apply Fin.ext; simp[UG.pc]
  unfold UG.cfg
  rw[hz]
  rfl
 have hr:=UG.wrap_runs a b (x i)
 change UG.runs p p (UG.right [] (x i)) []
  (UG.right [] (a++x i++b)) _ at hr
 unfold UG.runs at hr
 rw[h0] at hr
 refine ⟨_,_,?_,hr,UG.halt p _,rfl⟩
 rw[pow_one,Nat.mul_add,Nat.mul_one]
 have hmul:=Nat.mul_le_mul_right (x i).length (show 2≤2*a.length+3*b.length+4 by omega)
 omega
end CG
namespace Reg
open BindTM
open UG (right left turn_left turn_right)
variable {s:ℕ}
private def R(q:Fin (s+1)) (l r:Word):Cfg s:=⟨q,right l r⟩
private def L(q:Fin (s+1)) (l r:Word):Cfg s:=⟨q,left l r⟩
private def run(M:Machine s) (x y:Cfg s) (k:ℕ):Prop:=
 (tick M)^[k] (some x)=some y
private theorem chain{M:Machine s}{x y z:Cfg s}{i j:ℕ}
  (f:run M x y i) (g:run M y z j):run M x z (i+j):=by
 unfold run at*
 rw[Nat.add_comm,Function.iterate_add_apply,f,g]
private theorem moveL{M:Machine s}{q q':Fin (s+1)}(l r:Word)
  (h:M q (right l r).head=some (q',.move .left)):
  run M (R q l r) (L q' l r) 1:=by
 change (M q (right l r).head).map _=_
 rw[h]
 change some (⟨q',(right l r).move .left⟩:Cfg s)=_
 rw[turn_left]
 rfl
private theorem moveR{M:Machine s}{q q':Fin (s+1)}(l r:Word)
  (h:M q (left l r).head=some (q',.move .right)):
  run M (L q l r) (R q' l r) 1:=by
 change (M q (left l r).head).map _=_
 rw[h]
 change some (⟨q',(left l r).move .right⟩:Cfg s)=_
 rw[turn_right]
 rfl
private def embed(i:ℕ) (q:Fin (s+1)):Fin (i+s+1):=⟨i+q.val,by omega⟩
private def seek(i:ℕ) (M:Machine s):Machine (i+s):=fun q a=>
 if h:q.val< i then
  if a=some false then some (⟨q.val+1,by omega⟩,.move .right)
  else some (q,.move .right)
 else (M ⟨q.val-i,by omega⟩ a).map (fun p=>(embed i p.1,p.2))
private theorem seek_step(i:ℕ)(M:Machine s)(q:Fin (s+1))(a:Option Bool):
  seek i M (embed i q) a=(M q a).map (fun p=>(embed i p.1,p.2)):=by
 have h:¬(embed i q).val< i:=by simp only[embed]; omega
 simp only[seek,dite_eq_right h]
 have e:(⟨(embed i q).val-i,by simp only[embed]; omega⟩:Fin (s+1))=q:=by
  apply Fin.ext
  simp only[embed]
  omega
 rw[e]
private def cntAt(s i j:ℕ) (h:j≤ i):Fin (i+s+1):=⟨j,by omega⟩
private theorem cross(M:Machine s)(i j:ℕ)(hj:j< i)(n:ℕ)(l r:Word):
  run (seek i M) (R (cntAt s i j hj.le) l (field n++r))
   (R (cntAt s i (j+1) hj) ((field n).reverse++l) r) (field n).length:=by
 induction n generalizing l with
 | zero=>
  have hs:seek i M (cntAt s i j hj.le) (some false)=
    some (cntAt s i (j+1) hj,.move .right):=by
   simp[seek,cntAt,hj]
  change (seek i M (cntAt s i j hj.le) (some false)).map _=_
  rw[hs]
  rfl
 | succ n ih=>
  have hs:seek i M (cntAt s i j hj.le) (some true)=
    some (cntAt s i j hj.le,.move .right):=by
   simp[seek,cntAt,hj]
  have h:run (seek i M)
    (R (cntAt s i j hj.le) l (true::(field n++r)))
    (R (cntAt s i j hj.le) (true::l) (field n++r)) 1:=by
   change (seek i M (cntAt s i j hj.le) (some true)).map _=_
   rw[hs]
   rfl
  have he:field (n+1)=true::field n:=by rw[field,List.replicate_succ]; rfl
  rw[he,cons_append,reverse_cons,append_assoc,
   singleton_append,length_cons,Nat.add_comm (field n).length 1]
  exact chain h (ih (true::l))
private theorem seek_fields(M:Machine s)(i:ℕ)(xs:List ℕ)(j:ℕ)
  (hj:j+xs.length=i) (l r:Word):
  run (seek i M)
   (R (cntAt s i j (by omega)) l (xs.flatMap field++r))
   (R (embed i (0:Fin (s+1))) ((xs.flatMap field).reverse++l) r)
   (xs.flatMap field).length:=by
 induction xs generalizing j l with
 | nil=>
  simp only[length_nil,Nat.add_zero] at hj
  subst j
  rfl
 | cons n xs ih=>
  rw[length_cons] at hj
  have h₁:=cross M i j (by omega) n l (xs.flatMap field++r)
  have h₂:=ih (j+1) (by omega) ((field n).reverse++l)
  rw[flatMap_cons,append_assoc,List.reverse_append,
   append_assoc,length_append]
  exact chain h₁ h₂
private theorem seek_clean(i:ℕ)(M:Machine s)(xs:List ℕ)(hx:xs.length=i)
  (r y:Word) (t k:ℕ) (z:Cfg s)
  (h:run M (R 0 (xs.flatMap field).reverse r) z k)
  (hh:TM0.step M z=none) (hy:z.Tape=Tape.mk₁ (y.map some))
  (ht:(xs.flatMap field).length+k≤t):
  Clean (seek i M) (xs.flatMap field++r) y t:=by
 have h₀:=seek_fields M i xs 0 (by omega) [] r
 rw[append_nil] at h₀
 have h₁:=sim M (seek i M) (embed i) (by
  intro q a j u hu
  rw[seek_step,hu]
  rfl) _ _ _ h
 have h₂:run (seek i M)
   (R (embed i (0:Fin (s+1))) (xs.flatMap field).reverse r) (liftC (embed i) z) k:=h₁
 refine ⟨_,liftC (embed i) z,ht,chain h₀ h₂,?_,hy⟩
 have hn:M z.q z.Tape.head=none:=by
  simpa only[TM0.step,Option.map_eq_none_iff] using hh
 change (seek i M (embed i z.q) z.Tape.head).map _=none
 rw[seek_step,hn]
 rfl
end Reg
namespace Reg
open BindTM
private def carry(b:Bool):Fin 6:=if b then 2 else 1
private def relay(b:Bool):Fin 6:=if b then 4 else 3
private def push(b:Bool):Machine 5:=fun q a=>
 match q.val with
 | 0=>some (carry b,.move .left)
 | 1=>some (match a with | none=>5 | some d=>relay d,.write (some false))
 | 2=>some (match a with | none=>5 | some d=>relay d,.write (some true))
 | 3=>some (1,.move .left)
 | 4=>some (2,.move .left)
 | _=>none
private theorem carry_run(b d:Bool)(l r:Word):
  run (push b) (L (carry d) l r) (R 5 [] (l.reverse++d::r)) (2*l.length+1):=by
 induction l generalizing d r with
 | nil=>cases d <;> rfl
 | cons a l ih=>
  have h:run (push b) (L (carry d) (a::l) r) (L (carry a) l (d::r)) 2:=by
   cases a <;> cases d <;> rfl
  rw[reverse_cons,append_assoc,singleton_append,length_cons,
   show 2*(l.length+1)+1=2+(2*l.length+1) by omega]
  exact chain h (ih a (d::r))
private theorem push_run(b:Bool)(p r:Word):
  run (push b) (R 0 p.reverse r) (R 5 [] (p++b::r)) (2*p.length+2):=by
 have h:run (push b) (R 0 p.reverse r) (L (carry b) p.reverse r) 1:=
  moveL _ _ rfl
 have h':=carry_run b b p.reverse r
 rw[reverse_reverse,length_reverse] at h'
 rw[show 2*p.length+2=1+(2*p.length+1) by omega]
 exact chain h h'
private def pop(keepZero:Bool):Machine 9:=fun q a=>
 match q.val with
 | 0=>if keepZero && decide (a=some false) then some (9,.move .left)
     else some (1,.move .left)
 | 1=>
  match a with
  | none=>some (5,.move .right)
  | some d=>some (if d then 3 else 2,.move .right)
 | 2=>some (4,.write (some false))
 | 3=>some (4,.write (some true))
 | 4=>some (8,.move .left)
 | 5=>some (6,.write none)
 | 6=>some (7,.move .right)
 | 8=>some (1,.move .left)
 | 9=>if a.isSome then some (9,.move .left) else some (7,.move .right)
 | _=>none
private theorem pull(z b:Bool)(l r:Word):
  run (pop z) (R 8 l (b::r)) (R 7 [] (l.reverse++r)) (4*l.length+4):=by
 induction l generalizing b r with
 | nil=>
  have he:ListBlank.mk [none]=ListBlank.mk ([]:List (Option Bool)):=
   Quotient.sound (show BlankRel [none] ([]:List (Option Bool)) from Or.inr ⟨1,rfl⟩)
  have h₀:run (pop z) (R 8 [] (b::r)) (L 1 [] (b::r)) 1:=moveL _ _ rfl
  have h₁:run (pop z) (L 1 [] (b::r)) (R 5 [] (b::r)) 1:=moveR _ _ rfl
  have h₂:run (pop z) (R 5 [] (b::r)) (R 7 [] r) 2:=by
   change some (⟨7,Tape.mk' (ListBlank.mk [none]) (ListBlank.mk (r.map some))⟩:Cfg 9)=_
   rw[he]
   rfl
  exact chain (i:=2) (j:=2) (chain (i:=1) (j:=1) h₀ h₁) h₂
 | cons a l ih=>
  have h:run (pop z) (R 8 (a::l) (b::r)) (R 8 l (a::a::r)) 4:=by
   cases a <;> rfl
  rw[reverse_cons,append_assoc,singleton_append,length_cons,
   show 4*(l.length+1)+4=4+(4*l.length+4) by omega]
  exact chain h (ih a (a::r))
private theorem pop_run(z b:Bool)(p r:Word)(h:z=false∨b=true):
  run (pop z) (R 0 p.reverse (b::r)) (R 7 [] (p++r)) (4*p.length+4):=by
 have e:tick (pop z) (some (R 0 p.reverse (b::r)))=
   tick (pop z) (some (R 8 p.reverse (b::r))):=by
  rcases h with rfl | rfl
  ·rfl
  ·cases z <;> rfl
 have hr:=pull z b p.reverse r
 rw[reverse_reverse,length_reverse] at hr
 unfold run at hr ⊢
 rw[Function.iterate_succ_apply] at hr ⊢
 rw[e,hr]
private theorem back(l r:Word):
  run (pop true) (L 9 l r) (R 7 [] (l.reverse++r)) (l.length+1):=by
 induction l generalizing r with
 | nil=>exact moveR _ _ rfl
 | cons b l ih=>
  have h:run (pop true) (L 9 (b::l) r) (L 9 l (b::r)) 1:=rfl
  rw[reverse_cons,append_assoc,singleton_append,
   length_cons,show l.length+1+1=1+(l.length+1) by omega]
  exact chain h (ih (b::r))
private theorem keep_run(p r:Word):
  run (pop true) (R 0 p.reverse (false::r)) (R 7 [] (p++false::r)) (p.length+2):=by
 have h:run (pop true) (R 0 p.reverse (false::r)) (L 9 p.reverse (false::r)) 1:=
  moveL _ _ rfl
 have h':=back p.reverse (false::r)
 rw[reverse_reverse,length_reverse] at h'
 rw[show p.length+2=1+(p.length+1) by omega]
 exact chain h h'
end Reg
namespace Reg
open BindTM
private theorem insert_clean(i:ℕ)(xs:List ℕ)(hx:xs.length=i)(b:Bool)(r:Word):
  Clean (seek i (push b)) (xs.flatMap field++r) (xs.flatMap field++b::r)
   (3*((xs.flatMap field++r).length+1)^1):=by
 refine seek_clean i (push b) xs hx r _ _ _ _ (push_run b (xs.flatMap field) r) rfl rfl ?_
 rw[pow_one,length_append]
 omega
private theorem delete_clean(i:ℕ)(xs:List ℕ)(hx:xs.length=i)(b:Bool)(r:Word):
  Clean (seek i (pop false)) (xs.flatMap field++b::r) (xs.flatMap field++r)
   (5*((xs.flatMap field++b::r).length+1)^1):=by
 refine seek_clean i (pop false) xs hx (b::r) _ _ _ _
  (pop_run false b (xs.flatMap field) r (Or.inl rfl)) rfl rfl ?_
 rw[pow_one,length_append]
 omega
private theorem dec_clean(i:ℕ)(xs:List ℕ)(hx:xs.length=i)(m:ℕ)(r:Word):
  Clean (seek i (pop true)) (xs.flatMap field++(field m++r))
   (xs.flatMap field++(field (m-1)++r))
   (5*((xs.flatMap field++(field m++r)).length+1)^1):=by
 rw[pow_one,length_append]
 cases m with
 | zero=>
  refine seek_clean i (pop true) xs hx (false::r) _ _ _ _
   (keep_run (xs.flatMap field) r) rfl rfl ?_
  omega
 | succ m=>
  have he:field (m+1)=true::field m:=by rw[field,List.replicate_succ]; rfl
  rw[he,cons_append,Nat.add_sub_cancel]
  refine seek_clean i (pop true) xs hx (true::(field m++r)) _ _ _ _
   (pop_run true true (xs.flatMap field) (field m++r) (Or.inr rfl)) rfl rfl ?_
  omega
variable {ι:Type}
private theorem insAt(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (b:Bool) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++r j)
   (fun j=>(xs j).flatMap field++b::r j):=
 ⟨i+5,seek i (push b),3,1,fun j=>insert_clean i (xs j) (hx j) b (r j)⟩
private theorem delAt(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (b:ι→Bool) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++b j::r j)
   (fun j=>(xs j).flatMap field++r j):=
 ⟨i+9,seek i (pop false),5,1,fun j=>delete_clean i (xs j) (hx j) (b j) (r j)⟩
private theorem incr(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++(field (m j)++r j))
   (fun j=>(xs j).flatMap field++(field (m j+1)++r j)):=by
 simpa only[field,List.replicate_succ,cons_append] using
  insAt i xs hx true (fun j=>field (m j)++r j)
private theorem decr(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++(field (m j)++r j))
   (fun j=>(xs j).flatMap field++(field (m j-1)++r j)):=
 ⟨i+9,seek i (pop true),5,1,fun j=>dec_clean i (xs j) (hx j) (m j) (r j)⟩
end Reg
namespace LoopTM
open BindTM
private def loop{s:ℕ} (M:Machine s):Machine (s+1):=fun q a=>
 Fin.cases
  (if a=some true then some ((0:Fin (s+1)).succ,.write a) else none)
  (fun r=>
   match M r a with
   | some (j,u)=>some (j.succ,u)
   | none=>some (0,.write a)) q
private def start(s:ℕ) (x:Word):Cfg (s+1):=TM0.init (x.map some)
private theorem guard_false{s:ℕ}(M:Machine s)(x:Word)(h:x.head?≠some true):
  TM0.step (loop M) (start s x)=none:=by
 cases x with
 | nil=>rfl
 | cons b x=>
  cases b with
  | false=>rfl
  | true=>exact (h rfl).elim
private theorem enter{s:ℕ}(M:Machine s)(x:Word)(h:x.head?=some true):
  tick (loop M) (some (start s x))=
   some (liftC Fin.succ (TM0.init (x.map some):Cfg s)):=by
 cases x with
 | nil=>cases h
 | cons b x=>
  cases b with
  | false=>cases h
  | true=>rfl
private theorem same_step{s:ℕ}(M:Machine s) (q a j u)(h:M q a=some (j,u)):
  loop M q.succ a=some (j.succ,u):=by
 simp[loop,h]
private theorem return_to_guard{s:ℕ}(M:Machine s)(z:Cfg s)(y:Word)
  (hh:TM0.step M z=none) (hy:z.Tape=Tape.mk₁ (y.map some)):
  tick (loop M) (some (liftC Fin.succ z))=some (start s y):=by
 have hm:M z.q z.Tape.head=none:=by
  simpa only[TM0.step,Option.map_eq_none_iff] using hh
 have h:loop M z.q.succ z.Tape.head=some (0,.write z.Tape.head):=by
  simp[loop,hm]
 change (loop M z.q.succ z.Tape.head).map _=_
 rw[h]
 change some (⟨0,z.Tape.write z.Tape.head⟩:Cfg (s+1))=_
 rw[Tape.write_self,hy]
 rfl
private theorem one_round{s:ℕ}(M:Machine s)(x y:Word)(t:ℕ)
  (go:x.head?=some true) (body:Clean M x y t):
  ∃k,k≤t∧(tick (loop M))^[k+2] (some (start s x))=some (start s y):=by
 obtain ⟨k,z,hk,he,hh,hy⟩:=body
 have run:=sim M (loop M) Fin.succ (same_step M) (TM0.init (x.map some)) z k he
 refine ⟨k,hk,?_⟩
 rw[Function.iterate_succ_apply',Function.iterate_succ_apply _ k,
  enter M x go,run,return_to_guard M z y hh hy]
private theorem traverse{s:ℕ}(M:Machine s)(x:ℕ→Word)(t:ℕ→ℕ)(k:ℕ)
  (go:∀i<k,(x i).head?=some true)
  (body:∀i<k,Clean M (x i) (x (i+1)) (t i)):
  ∃m,m≤∑ i∈Finset.range k,(t i+2)∧
   (tick (loop M))^[m] (some (start s (x 0)))=some (start s (x k)):=by
 induction k with
 | zero=>exact ⟨0,Nat.zero_le _,rfl⟩
 | succ k ih=>
  obtain ⟨m,hm,run⟩:=ih (fun i hi=>go i (by omega)) (fun i hi=>body i (by omega))
  obtain ⟨l,hl,r⟩:=one_round M (x k) (x (k+1)) (t k) (go k (by omega)) (body k (by omega))
  refine ⟨l+2+m,?_,?_⟩
  ·rw[Finset.sum_range_succ]
   omega
  ·rw[Function.iterate_add_apply,run,r]
private theorem trajectory_sum{s:ℕ}(M:Machine s)(x:ℕ→Word)(t:ℕ→ℕ)(k:ℕ)
  (go:∀i<k,(x i).head?=some true)
  (stop:(x k).head?≠some true)
  (body:∀i<k,Clean M (x i) (x (i+1)) (t i)):
  Clean (loop M) (x 0) (x k) (∑ i∈Finset.range k,(t i+2)):=by
 obtain ⟨m,hm,run⟩:=traverse M x t k go body
 exact ⟨m,start s (x k),hm,run,guard_false M (x k) stop,rfl⟩
private theorem trajectory{s:ℕ}(M:Machine s)(x:ℕ→Word)(k t:ℕ)
  (go:∀i<k,(x i).head?=some true)
  (stop:(x k).head?≠some true)
  (body:∀i<k,Clean M (x i) (x (i+1)) t):
  Clean (loop M) (x 0) (x k) (k*(t+2)):=by
 simpa only[Finset.sum_const,Finset.card_range,smul_eq_mul]
  using trajectory_sum M x (fun _=>t) k go stop body
private theorem monoC{s:ℕ}{M:Machine s}{x y:Word}{t t':ℕ}
  (h:Clean M x y t) (ht:t≤t'):Clean M x y t':=by
 obtain ⟨k,z,hk,he,hh,hy⟩:=h
 exact ⟨k,z,le_trans hk ht,he,hh,hy⟩
private theorem poly_trajectory{ι:Type}{s:ℕ}(M:Machine s)(x:ι→ℕ→Word)
  (k:ι→ℕ) (c d a p:ℕ)
  (go:∀i,∀j<k i,(x i j).head?=some true)
  (stop:∀i,(x i (k i)).head?≠some true)
  (count:∀i,k i≤c*((x i 0).length+1)^d)
  (body:∀i,∀j<k i,Clean M (x i j) (x i (j+1)) (a*((x i 0).length+1)^p)):
  PC (fun i=>x i 0) (fun i=>x i (k i)):=by
 refine ⟨s+1,loop M,c*(a+2),d+p,fun i=>?_⟩
 apply monoC (trajectory M (x i) (k i) _ (go i) (stop i) (body i))
 let n:=(x i 0).length+1
 have hp:1≤n^p:=Nat.one_le_pow _ _ (Nat.succ_pos _)
 have ht:a*n^p+2≤(a+2)*n^p:=by rw[Nat.add_mul]; omega
 calc
  _≤c*n^d*((a+2)*n^p):=Nat.mul_le_mul (count i) ht
  _=c*(a+2)*n^(d+p):=by rw[pow_add]; ring
private abbrev Edge{ι:Type} (k:ι→ℕ):={e:ι×ℕ // e.2<k e.1}
private theorem iteratePC{ι:Type}(x:ι→ℕ→Word)(k:ι→ℕ)
  (go:∀i,∀j<k i,(x i j).head?=some true)
  (stop:∀i,(x i (k i)).head?≠some true)
  (count:∃c d:ℕ,∀i,k i≤c*((x i 0).length+1)^d)
  (width:∃b q:ℕ,∀i,∀j<k i,(x i j).length+1≤b*((x i 0).length+1)^q)
  (body:PC (fun e:Edge k=>x e.val.1 e.val.2)
    (fun e:Edge k=>x e.val.1 (e.val.2+1))):
  PC (fun i=>x i 0) (fun i=>x i (k i)):=by
 obtain ⟨c,d,hcount⟩:=count
 obtain ⟨b,q,hwidth⟩:=width
 obtain ⟨s,M,a,p,hrun⟩:=body
 apply poly_trajectory M x k c d (a*b^p) (q*p) go stop hcount
 intro i j hj
 apply monoC (hrun ⟨(i,j),hj⟩)
 calc
  _≤a*(b*((x i 0).length+1)^q)^p:=
   Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hwidth i j hj) p)
  _=a*b^p*((x i 0).length+1)^(q*p):=by rw[mul_pow,pow_mul,mul_assoc]
end LoopTM
namespace CondTM
open BindTM
private def yes{s:ℕ} (r:ℕ) (q:Fin (s+1)):Fin (s+r+2+1):=⟨1+q.val,by omega⟩
private def no(s:ℕ) {r:ℕ} (q:Fin (r+1)):Fin (s+r+2+1):=⟨s+2+q.val,by omega⟩
private def branch{s r:ℕ} (M:Machine s) (N:Machine r):Machine (s+r+2):=fun q a=>
 if ha:q.val=0 then
  if a=some true then some (yes r (0:Fin (s+1)),.write a)
  else some (no s (0:Fin (r+1)),.write a)
 else if hb:q.val<s+2 then
  (M ⟨q.val-1,by omega⟩ a).map (fun u=>(yes r u.1,u.2))
 else (N ⟨q.val-(s+2),by omega⟩ a).map (fun u=>(no s u.1,u.2))
private theorem on_yes{s r:ℕ}(M:Machine s)(N:Machine r)(q:Fin (s+1))(a:Option Bool):
  branch M N (yes r q) a=(M q a).map (fun u=>(yes r u.1,u.2)):=by
 have ha:(yes r q).val≠0:=by simp only[yes]; omega
 have hb:(yes r q).val<s+2:=by simp only[yes]; omega
 simp only[branch,dite_eq_right ha,dite_eq_left hb]
 have hq:(⟨(yes r q).val-1,by simp only[yes]; omega⟩:Fin (s+1))=q:=by
  apply Fin.ext
  simp[yes]
 rw[hq]
private theorem on_no{s r:ℕ}(M:Machine s)(N:Machine r)(q:Fin (r+1))(a:Option Bool):
  branch M N (no s q) a=(N q a).map (fun u=>(no s u.1,u.2)):=by
 have ha:(no s q).val≠0:=by simp only[no]; omega
 have hb:¬(no s q).val<s+2:=by simp only[no]; omega
 simp only[branch,dite_eq_right ha,dite_eq_right hb]
 have hq:(⟨(no s q).val-(s+2),by simp only[no]; omega⟩:Fin (r+1))=q:=by
  apply Fin.ext
  simp[no]
 rw[hq]
private theorem dispatch{s n:ℕ}(M:Machine s)(P:Machine n)(f:Fin (s+1)→Fin (n+1))
  (x y:Word) (t:ℕ)
  (start:P 0 (Tape.mk₁ (x.map some)).head=
   some (f 0,.write (Tape.mk₁ (x.map some)).head))
  (next:∀q a,P (f q) a=(M q a).map (fun u=>(f u.1,u.2)))
  (run:Clean M x y t):Clean P x y (t+1):=by
 obtain ⟨k,z,hk,he,hh,hy⟩:=run
 have h0:tick P (some (TM0.init (x.map some)))=
   some (liftC f (TM0.init (x.map some):Cfg s)):=by
  change (P 0 (Tape.mk₁ (x.map some)).head).map _=_
  rw[start]
  change some (⟨f 0,(Tape.mk₁ (x.map some)).write (Tape.mk₁ (x.map some)).head⟩:Cfg n)=_
  rw[Tape.write_self]
  rfl
 have h1:=sim M P f (by
  intro q c j u h
  rw[next,h]
  rfl) (TM0.init (x.map some)) z k he
 refine ⟨k+1,liftC f z,by omega,?_,?_,hy⟩
 ·rw[Function.iterate_succ_apply,h0,h1]
 ·have hz:M z.q z.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hh
  change (P (f z.q) z.Tape.head).map _=none
  rw[next,hz]
  rfl
private theorem pad_time(n a b p q:ℕ)(hab:a≤b)(hpq:p≤q):
  a*(n+1)^p+1≤(b+1)*(n+1)^q:=by
 have h1:=Nat.mul_le_mul hab (Nat.pow_le_pow_right (Nat.succ_pos n) hpq)
 have h2:=Nat.one_le_pow q (n+1) (Nat.succ_pos n)
 rw[Nat.add_mul,one_mul]
 exact Nat.add_le_add h1 h2
private theorem by_head{ι:Type}(x y:ι→Word)
  (ht:PC (fun i:{i // (x i).head?=some true}=>x i.val) (fun i=>y i.val))
  (hf:PC (fun i:{i // (x i).head?≠some true}=>x i.val) (fun i=>y i.val)):
  PC x y:=by
 obtain ⟨s,M,a,p,yesRun⟩:=ht
 obtain ⟨r,N,b,q,noRun⟩:=hf
 refine ⟨s+r+2,branch M N,a+b+1,p+q,fun i=>?_⟩
 by_cases h:(x i).head?=some true
 ·apply LoopTM.monoC _ (pad_time (x i).length a (a+b) p (p+q)
   (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  apply dispatch M (branch M N) (yes r) _ _ _ _ (on_yes M N) (yesRun ⟨i,h⟩)
  have he:(Tape.mk₁ ((x i).map some)).head=some true:=by
   generalize x i=w at*
   cases w with
   | nil=>cases h
   | cons bit w=>exact h
  rw[he]
  rfl
 ·apply LoopTM.monoC _ (pad_time (x i).length b (a+b) q (p+q)
   (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  apply dispatch N (branch M N) (no s) _ _ _ _ (on_no M N) (noRun ⟨i,h⟩)
  have he:(Tape.mk₁ ((x i).map some)).head≠some true:=by
   generalize x i=w at*
   cases w with
   | nil=>exact h
   | cons bit w=>exact h
  simp only[branch,Fin.val_zero,dite_eq_left (rfl:(0:ℕ)=0),ite_eq_right he]
private def strip:Machine 2:=fun q _=>
 match q.val with
 | 0=>some (1,.write none)
 | 1=>some (2,.move .right)
 | _=>none
private theorem remove_flag{ι:Type}(b:ι→Bool)(x:ι→Word):
  PC (fun i=>b i::x i) x:=by
 refine ⟨2,strip,2,0,fun i=>?_⟩
 let z:Cfg 2:=⟨2,Tape.mk₂ [none] ((x i).map some)⟩
 refine ⟨2,z,by simp,rfl,rfl,?_⟩
 have hb:ListBlank.mk ([none]:List (Option Bool))=ListBlank.mk []:=
  ListBlank.cons_head_tail (ListBlank.mk [])
 change Tape.mk' (ListBlank.mk [none]) (ListBlank.mk ((x i).map some))=_
 rw[hb]
 rfl
private theorem restrict{ι κ:Type}{x y:ι→Word}(h:PC x y)(f:κ→ι):
  PC (fun i=>x (f i)) (fun i=>y (f i)):=by
 obtain ⟨s,M,c,p,run⟩:=h
 exact ⟨s,M,c,p,fun i=>run (f i)⟩
end CondTM
namespace LoopTM
open BindTM CondTM
private abbrev Reach{ι:Type} (k:ι→ℕ):={e:ι×ℕ // e.2≤k e.1}
private theorem guardPC{ι:Type}(x:ι→ℕ→Word)(k:ι→ℕ)(guard:ι→ℕ→Bool)
  (go:∀i,∀j<k i,guard i j=true) (stop:∀i,guard i (k i)=false)
  (count:∃c d:ℕ,∀i,k i≤c*((x i 0).length+1)^d)
  (width:∃b q:ℕ,∀i,∀j<k i,(x i j).length+1≤b*((x i 0).length+1)^q)
  (body:PC (fun e:Edge k=>x e.val.1 e.val.2)
    (fun e:Edge k=>x e.val.1 (e.val.2+1)))
  (checker:PC (fun e:Reach k=>x e.val.1 e.val.2)
    (fun e=>guard e.val.1 e.val.2::x e.val.1 e.val.2)):
  PC (fun i=>x i 0) (fun i=>x i (k i)):=by
 let y (i:ι) (j:ℕ):Word:=guard i j::x i j
 have init:PC (fun i=>x i 0) (fun i=>y i 0):=
  CondTM.restrict checker (fun i=>⟨(i,0),Nat.zero_le _⟩)
 have iter:PC (fun e:Edge k=>y e.val.1 e.val.2)
   (fun e=>y e.val.1 (e.val.2+1)):=
  seqC
   (remove_flag (fun e:Edge k=>guard e.val.1 e.val.2) (fun e=>x e.val.1 e.val.2))
   (seqC body (CondTM.restrict checker
    (fun e:Edge k=>⟨(e.val.1,e.val.2+1),e.property⟩)))
 have done:PC (fun i=>y i (k i)) (fun i=>x i (k i)):=
  remove_flag (fun i=>guard i (k i)) (fun i=>x i (k i))
 refine seqC init (seqC ?_ done)
 apply iteratePC y k _ _ _ _ iter
 ·intro i j hj
  simp[y,go i j hj]
 ·intro i
  simp[y,stop i]
 ·obtain ⟨c,d,hc⟩:=count
  refine ⟨c,d,fun i=>le_trans (hc i) ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp[y]) _)
 ·obtain ⟨b,q,hb⟩:=width
  refine ⟨b+1,q,fun i j hj=>?_⟩
  rw[show (y i j).length=(x i j).length+1 from rfl]
  exact le_trans (Nat.succ_le_succ (hb i j hj))
   (le_trans (pad_time _ b b q q le_rfl le_rfl)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp[y]) _)))
end LoopTM
namespace CondTM
open BindTM Reg
private def remember(b:Bool):Fin 4:=if b then 2 else 1
private def readback:Machine 3:=fun q a=>
 match q.val with
 | 0=>some (remember (a.getD false),.move .left)
 | 1=>if a.isSome then some (1,.move .left) else some (3,.write (some false))
 | 2=>if a.isSome then some (2,.move .left) else some (3,.write (some true))
 | _=>none
private theorem remember_left(b:Bool)(l r:Word):
  run readback (L (remember b) l r) (R 3 [] (b::(l.reverse++r))) (l.length+1):=by
 induction l generalizing r with
 | nil=>cases b <;> rfl
 | cons v l ih=>
  have h:run readback (L (remember b) (v::l) r) (L (remember b) l (v::r)) 1:=by
   cases b <;> rfl
  simpa only[reverse_cons,append_assoc,singleton_append,length_cons,
   Nat.one_add] using Reg.chain h (ih (v::r))
private theorem readback_run(l r:Word):
  run readback (R 0 l.reverse r) (R 3 [] (r.headD false::(l++r))) (l.length+2):=by
 have h:run readback (R 0 l.reverse r) (L (remember (r.headD false)) l.reverse r) 1:=by
  apply Reg.moveL
  cases r <;> rfl
 have g:=remember_left (r.headD false) l.reverse r
 rw[reverse_reverse,length_reverse] at g
 rw[show l.length+2=1+(l.length+1) by omega]
 exact Reg.chain h g
private theorem peek{ι:Type}(k:ℕ)(l:ι→List ℕ)(rest:ι→Word)
  (hlen:∀i,(l i).length=k):
  PC (fun i=>(l i).flatMap field++rest i)
   (fun i=>(rest i).headD false::((l i).flatMap field++rest i)):=by
 refine ⟨k+3,seek k readback,2,1,fun i=>?_⟩
 apply seek_clean k readback (l i) (hlen i) (rest i) _ _ _ _
  (readback_run ((l i).flatMap field) (rest i)) rfl rfl
 rw[length_append,pow_one]
 omega
end CondTM
namespace Reg
open BindTM LoopTM
variable {ι:Type}
private def layout(p:Word) (a b c:ℕ) (r:Word):Word:=
 field a++(field b++(p++(field c++r)))
private theorem drain_step(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (a c:ι→ℕ) (r:ι→Word):
  PC (fun j=>layout ((xs j).flatMap field) (a j) (a j) (c j) (r j))
   (fun j=>layout ((xs j).flatMap field) (a j+1) (a j+1) (c j-1) (r j)):=by
 have h₀:=decr (i+2) (fun j=>a j::a j::xs j)
  (by intro j; simp[hx]) c r
 have h₁:=incr 1 (fun j=>[a j]) (fun _=>rfl) a
  (fun j=>(xs j).flatMap field++(field (c j-1)++r j))
 have h₂:=incr 0 (fun _=>[]) (fun _=>rfl) a
  (fun j=>field (a j+1)++((xs j).flatMap field++(field (c j-1)++r j)))
 simp only[flatMap_cons,flatMap_nil,append_nil,nil_append,
  append_assoc] at h₀ h₁ h₂
 exact seqC (seqC h₀ h₁) h₂
private theorem refill_step(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (a b c:ι→ℕ) (r:ι→Word):
  PC (fun j=>layout ((xs j).flatMap field) (a j) (b j) (c j) (r j))
   (fun j=>layout ((xs j).flatMap field) (a j-1) (b j) (c j+1) (r j)):=by
 have h₀:=incr (i+2) (fun j=>a j::b j::xs j)
  (by intro j; simp[hx]) c r
 have h₁:=decr 0 (fun _=>[]) (fun _=>rfl) a
  (fun j=>field (b j)++((xs j).flatMap field++(field (c j+1)++r j)))
 simp only[flatMap_cons,flatMap_nil,nil_append,append_assoc] at h₀ h₁
 exact seqC h₀ h₁
private def drain(p r:Word) (m j:ℕ):Word:=layout p j j (m-j) r
private def refill(p r:Word) (m j:ℕ):Word:=layout p (m-j) m j r
private theorem drain_body(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun e:Edge m=>drain ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) e.val.2)
   (fun e=>drain ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) (e.val.2+1)):=by
 simpa only[drain,Nat.sub_sub] using
  drain_step i (fun e:Edge m=>xs e.val.1) (fun e=>hx e.val.1)
   (fun e=>e.val.2) (fun e=>m e.val.1-e.val.2) (fun e=>r e.val.1)
private theorem refill_body(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun e:Edge m=>refill ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) e.val.2)
   (fun e=>refill ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) (e.val.2+1)):=by
 simpa only[refill,Nat.sub_sub] using
  refill_step i (fun e:Edge m=>xs e.val.1) (fun e=>hx e.val.1)
   (fun e=>m e.val.1-e.val.2) (fun e=>m e.val.1) (fun e=>e.val.2) (fun e=>r e.val.1)
private theorem posFld(n:ℕ)(hn:0<n)(r:Word):
  (field n++r).head?=some true:=by
 cases n with
 | zero=>omega
 | succ n=>rw[field,List.replicate_succ]; rfl
private theorem restore(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>layout ((xs j).flatMap field) (m j) (m j) 0 (r j))
   (fun j=>layout ((xs j).flatMap field) 0 (m j) (m j) (r j)):=by
 have h:PC
   (fun j=>refill ((xs j).flatMap field) (r j) (m j) 0)
   (fun j=>refill ((xs j).flatMap field) (r j) (m j) (m j)):=by
  refine iteratePC (fun j=>refill ((xs j).flatMap field) (r j) (m j)) m
   ?_ ?_ ?_ ?_ (refill_body i xs hx m r)
  ·intro j t ht
   exact posFld (m j-t) (by omega) _
  ·intro j
   simp only[refill,layout,Nat.sub_self]
   exact fun h=>Bool.false_ne_true (Option.some.inj h)
  ·refine ⟨1,1,fun j=>?_⟩
   simp only[refill,layout,field,length_append,length_replicate,one_mul,pow_one]
   omega
  ·refine ⟨1,1,fun j t ht=>?_⟩
   simp only[refill,layout,field,length_append,length_replicate,one_mul,pow_one]
   omega
 simpa only[refill,Nat.sub_zero,Nat.sub_self] using h
end Reg
namespace Reg
open BindTM LoopTM
variable {ι:Type}
private theorem duplicate(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>layout ((xs j).flatMap field) 0 0 (m j) (r j))
   (fun j=>layout ((xs j).flatMap field) (m j) (m j) 0 (r j)):=by
 let guard (j:ι) (t:ℕ):=(field (m j-t)++r j).headD false
 have h:PC
   (fun j=>drain ((xs j).flatMap field) (r j) (m j) 0)
   (fun j=>drain ((xs j).flatMap field) (r j) (m j) (m j)):=by
  refine guardPC (fun j=>drain ((xs j).flatMap field) (r j) (m j)) m guard
   ?_ ?_ ?_ ?_ (drain_body i xs hx m r) ?_
  ·intro j t ht
   have hp:=posFld (m j-t) (by omega) (r j)
   unfold guard
   revert hp
   cases (field (m j-t)++r j) <;> simp
  ·intro j
   simp only[guard,Nat.sub_self]
   rfl
  ·refine ⟨1,1,fun j=>?_⟩
   simp only[drain,layout,field,length_append,length_replicate,one_mul,pow_one]
   omega
  ·refine ⟨2,1,fun j t ht=>?_⟩
   simp only[drain,layout,field,length_append,length_replicate,pow_one]
   omega
  ·simpa only[drain,layout,guard,flatMap_cons,append_assoc] using
    CondTM.peek (i+2) (fun e:Reach m=>e.val.2::e.val.2::xs e.val.1)
     (fun e=>field (m e.val.1-e.val.2)++r e.val.1)
     (by intro e; simp[hx])
 simpa only[drain,Nat.sub_zero,Nat.sub_self] using h
private theorem copy(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++(field (m j)++r j))
   (fun j=>field (m j)++((xs j).flatMap field++(field (m j)++r j))):=by
 let x (j:ι):=(xs j).flatMap field++(field (m j)++r j)
 have setup:PC x (fun j=>layout ((xs j).flatMap field) 0 0 (m j) (r j)):=
  seqC (insAt 0 (fun _=>[]) (fun _=>rfl) false x)
   (insAt 0 (fun _=>[]) (fun _=>rfl) false (fun j=>false::x j))
 have finish:=CondTM.remove_flag (fun _=>false) (fun j=>field (m j)++x j)
 exact seqC setup (seqC (duplicate i xs hx m r)
  (seqC (restore i xs hx m r) finish))
end Reg
namespace Lang
open BindTM
variable {ι:Type}
private def enc(v:Env) (w:Word):Word:=v.flatMap field++w
private structure Frame(v r:ι→Env)(d:ℕ):Prop where
 size:∀i,(r i).length=d
 lookup:∀j,∃k:ℕ,∀i,read j (v i)=read k (r i)
 width:∀i,((v i).flatMap field).length≤((r i).flatMap field).length
private def Eval(f:Env→ℕ):Prop:=
 ∀{ι:Type} {v r:ι→Env} {d:ℕ},Frame v r d→∀w:ι→Word,
  PC (fun i=>enc (r i) (w i))
   (fun i=>field (f (v i))++enc (r i) (w i))
private def Writes(g:Env→Word):Prop:=
 ∀{ι:Type} {v r:ι→Env} {d:ℕ},Frame v r d→∀w:ι→Word,
  PC (fun i=>enc (r i) (w i))
   (fun i=>enc (r i) (g (v i)++w i))
private theorem Frame.pre{v r:ι→Env} {d}(h:Frame v r d)(m:ι→ℕ):
  Frame v (fun i=>m i::r i) (d+1):=by
 refine ⟨fun i=>by simp[h.size],fun j=>?_,fun i=>?_⟩
 ·obtain ⟨k,hk⟩:=h.lookup j
  exact ⟨k+1,hk⟩
 ·simp only[flatMap_cons,length_append]
  exact (h.width i).trans (Nat.le_add_left _ _)
private theorem Frame.extend{v r:ι→Env} {d}(h:Frame v r d)(m:ι→ℕ):
  Frame (fun i=>m i::v i) (fun i=>m i::r i) (d+1):=by
 refine ⟨(h.pre m).size,fun j=>?_,fun i=>?_⟩
 ·cases j with
  | zero=>exact ⟨0,fun i=>rfl⟩
  | succ j=>exact (h.pre m).lookup j
 ·simp only[flatMap_cons,length_append]
  exact Nat.add_le_add_left (h.width i) _
private theorem Frame.pull{v r:ι→Env} {d}(h:Frame v r d){J:Type}(p:J→ι):
  Frame (v∘p) (r∘p) d:=by
 refine ⟨fun j=>h.size (p j),fun i=>?_,fun j=>h.width (p j)⟩
 obtain ⟨k,hk⟩:=h.lookup i
 exact ⟨k,fun j=>hk (p j)⟩
end Lang
namespace Lang
open BindTM LoopTM
variable {ι:Type}
private theorem markLen(m:ℕ):(field m).length=m+1:=by simp[field]
private theorem pushConst(n:ℕ)(w:ι→Word):
  PC w (fun i=>field n++w i):=by
 simpa only[append_nil] using CG.clean_wrap w (field n) []
private theorem down1(n:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (n i)++w i) (fun i=>field (n i-1)++w i):=
 Reg.decr 0 (fun _=>[]) (fun _=>rfl) n w
private theorem countDn(k:ι→ℕ)(r:ι→ℕ→Word)
  (width:∃b q:ℕ,∀i,∀j<k i,(r i j).length≤b*(k i+(r i 0).length+1)^q)
  (step:PC (fun e:Edge k=>field (k e.val.1-e.val.2)++r e.val.1 e.val.2)
    (fun e=>field (k e.val.1-e.val.2)++r e.val.1 (e.val.2+1))):
  PC (fun i=>field (k i)++r i 0) (fun i=>r i (k i)):=by
 let x:=fun i j=>field (k i-j)++r i j
 have run:PC (fun i=>x i 0) (fun i=>x i (k i)):=by
  apply iteratePC x k
  ·intro i j hj
   have e:k i-j=(k i-(j+1))+1:=by omega
   simp[x,e,field,List.replicate_succ]
  ·intro i
   simp[x,field]
  ·refine ⟨1,1,fun i=>?_⟩
   simp only[x,length_append,markLen,pow_one,one_mul]
   omega
  ·obtain ⟨b,q,h⟩:=width
   refine ⟨b+1,max q 1,fun i j hj=>?_⟩
   simp only[x,length_append,markLen,Nat.sub_zero]
   have pos:1≤k i+1+(r i 0).length+1:=by omega
   have h1:=Nat.mul_le_mul_left b
    (Nat.pow_le_pow_left (show k i+(r i 0).length+1≤k i+1+(r i 0).length+1 by omega) q)
   have h2:=Nat.mul_le_mul_left b (Nat.pow_le_pow_right pos (le_max_left q 1))
   have h3:=Nat.pow_le_pow_right pos (le_max_right q 1)
   rw[pow_one] at h3
   rw[Nat.add_mul,one_mul]
   have h4:=h i j hj
   omega
  ·simpa only[x,Nat.sub_sub] using (seqC step
    (down1 (fun e:Edge k=>k e.val.1-e.val.2)
     (fun e=>r e.val.1 (e.val.2+1))))
 simp only[x,Nat.sub_self,Nat.sub_zero] at run
 exact seqC run (Reg.delAt 0 (fun _=>[]) (fun _=>rfl)
  (fun _=>false) (fun i=>r i (k i)))
private theorem ignoreStep(x:ι→Word):PC x x:=by
 simpa using CG.clean_wrap x [] []
private theorem wipe(k:ι→ℕ) (x:ι→Word):PC (fun i=>field (k i)++x i) x:=by
 apply countDn k (fun i _=>x i)
 ·exact ⟨1,1,fun i j _=>by rw[pow_one,one_mul];omega⟩
 ·exact ignoreStep _
end Lang
namespace Lang
open BindTM LoopTM
variable {ι:Type}
private theorem loadReg(j:ℕ):Eval (read j):=by
 intro ι v r d h w
 obtain ⟨k,hk⟩:=h.lookup j
 simp only[hk]
 by_cases p:k<d
 ·have lt (i:ι):k<(r i).length:=by rw[h.size]; exact p
  have len (i:ι):((r i).take k).length=k:=by
   rw[List.length_take,min_eq_left (lt i).le]
  have e (i:ι):enc (r i) (w i)=
    ((r i).take k).flatMap field++
     (field (read k (r i))++enc ((r i).drop (k+1)) (w i)):=by
   have e':=List.take_append_drop k (r i)
   rw[List.drop_eq_getElem_cons (lt i)] at e'
   have E:=congrArg (fun t=>enc t (w i)) e'.symm
   simpa only[enc,List.flatMap_append,flatMap_cons,append_assoc,read,
    List.getElem?_eq_getElem (lt i),Option.getD_some] using E
  simp only[e]
  exact Reg.copy k (fun i=>(r i).take k) len (fun i=>read k (r i))
   (fun i=>enc ((r i).drop (k+1)) (w i))
 ·have e (i:ι):read k (r i)=0:=by
   have l:(r i).length≤k:=by rw[h.size];omega
   simp[read,List.getElem?_eq_none l]
  simp only[e]
  exact pushConst 0 _
private theorem sumPair(a b:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (b i)++(field (a i)++w i))
   (fun i=>field (a i+b i)++w i):=by
 apply countDn b (fun i j=>field (a i+j)++w i)
 ·refine ⟨1,1,fun i j hj=>?_⟩
  simp only[length_append,markLen,pow_one,one_mul]
  omega
 ·simpa only[flatMap_cons,flatMap_nil,append_nil,Nat.add_assoc] using
   Reg.incr 1 (fun e:Edge b=>[b e.val.1-e.val.2]) (fun _=>rfl)
    (fun e=>a e.val.1+e.val.2) (fun e=>w e.val.1)
private theorem diffPair(a b:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (b i)++(field (a i)++w i))
   (fun i=>field (a i-b i)++w i):=by
 apply countDn b (fun i j=>field (a i-j)++w i)
 ·refine ⟨1,1,fun i j _=>?_⟩
  simp only[length_append,markLen,pow_one,one_mul]
  omega
 ·simpa only[flatMap_cons,flatMap_nil,append_nil,Nat.sub_sub] using
   Reg.decr 1 (fun e:Edge b=>[b e.val.1-e.val.2]) (fun _=>rfl)
    (fun e=>a e.val.1-e.val.2) (fun e=>w e.val.1)
private theorem Eval.bin{f g}(h:Eval f)(q:Eval g)(op:ℕ→ℕ→ℕ)
  (two:∀{J:Type} (a b:J→ℕ) (w:J→Word),
   PC (fun i=>field (b i)++(field (a i)++w i))
    (fun i=>field (op (a i) (b i))++w i)):
  Eval (fun v=>op (f v) (g v)):=by
 intro ι v r d t w
 let a:=fun i=>f (v i)
 let b:=fun i=>g (v i)
 have hq:=q (t.pre a) w
 simp only[enc,flatMap_cons,append_assoc] at hq
 exact seqC (seqC (h t w) hq) (two a b (fun i=>enc (r i) (w i)))
end Lang
namespace Lang
open BindTM LoopTM
variable {ι:Type}
private theorem accumulate(a t z:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (t i)++(field (a i)++(field (z i)++w i)))
   (fun i=>field (t i)++(field (a i)++(field (z i+a i)++w i))):=by
 let r:=fun i j=>field (t i)++(field (a i)++(field (z i+j)++w i))
 have duplicate:PC (fun i=>r i 0) (fun i=>field (a i)++r i 0):=by
  simpa only[r,Nat.add_zero,flatMap_cons,flatMap_nil,append_nil] using
   Reg.copy 1 (fun i=>[t i]) (fun _=>rfl) a (fun i=>field (z i)++w i)
 refine seqC duplicate (countDn a r ?_ ?_)
 ·refine ⟨1,1,fun i j hj=>?_⟩
  simp only[r,length_append,markLen,pow_one,one_mul]
  omega
 ·simpa only[r,flatMap_cons,flatMap_nil,append_nil,append_assoc,
   Nat.add_assoc] using
   Reg.incr 3 (fun e:Edge a=>
    [a e.val.1-e.val.2,t e.val.1,a e.val.1]) (fun _=>rfl)
    (fun e=>z e.val.1+e.val.2) (fun e=>w e.val.1)
private theorem product(a b:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (b i)++(field (a i)++w i))
   (fun i=>field (a i*b i)++w i):=by
 let r:=fun i j=>field (a i)++(field (a i*j)++w i)
 have setup:PC (fun i=>field (b i)++(field (a i)++w i))
   (fun i=>field (b i)++r i 0):=by
  simpa only[r,Nat.mul_zero,show field 0=[false] from rfl,cons_append,nil_append,
   flatMap_cons,flatMap_nil,append_nil,
   append_assoc] using
   Reg.insAt 2 (fun i=>[b i,a i]) (fun _=>rfl) false w
 refine seqC setup (seqC (countDn b r ?_ ?_)
  (wipe a (fun i=>field (a i*b i)++w i)))
 ·refine ⟨2,2,fun i j hj=>?_⟩
  simp only[r,length_append,markLen,Nat.mul_zero]
  let N:=b i+(a i+1+(0+1+(w i).length))+1
  have bound:a i*j≤N^2:=by
   rw[pow_two]
   exact Nat.mul_le_mul (by unfold N; omega) (by unfold N; omega)
  have linear:N≤N^2:=Nat.le_self_pow (by decide) _
  unfold N at bound linear
  omega
 ·simpa only[r,Nat.mul_succ] using
   accumulate (fun e:Edge b=>a e.val.1) (fun e=>b e.val.1-e.val.2)
    (fun e=>a e.val.1*e.val.2) (fun e=>w e.val.1)
end Lang
namespace Lang
open BindTM LoopTM
private theorem enc_cons(m:ℕ)(r:Env)(w:Word):
  enc (m::r) w=field m++enc r w:=by
 simp only[enc,flatMap_cons,append_assoc]
private theorem write_field{f:Env→ℕ} (ev:Eval f):Writes (fun v=>field (f v)):=by
 intro ι v r d h w
 let k:=fun i=>f (v i)
 let x:=fun i (j:ℕ)=>enc (r i) (field j++w i)
 have zero:PC (fun i=>field (k i)++enc (r i) (w i))
   (fun i=>field (k i)++x i 0):=by
  have e:=Reg.insAt (d+1) (fun i=>k i::r i)
   (fun i=>by simp[h.size]) false w
  simpa only[x,enc,flatMap_cons,append_assoc,
   show field 0=[false] from rfl,singleton_append] using e
 have width:∃b q:ℕ,∀i,∀j<k i,
   (x i j).length≤b*(k i+(x i 0).length+1)^q:=by
  refine ⟨1,1,fun i j hj=>?_⟩
  simp only[x,enc,length_append,markLen,pow_one,one_mul]
  omega
 have step:PC
   (fun e:Edge k=>field (k e.val.1-e.val.2)++x e.val.1 e.val.2)
   (fun e=>field (k e.val.1-e.val.2)++x e.val.1 (e.val.2+1)):=by
  have inc:=Reg.incr (d+1)
   (fun e:Edge k=>(k e.val.1-e.val.2)::r e.val.1)
   (fun e=>by simp[h.size]) (fun e=>e.val.2) (fun e=>w e.val.1)
  simpa only[x,enc,flatMap_cons,append_assoc] using inc
 exact seqC (ev h w) (seqC zero (countDn k x width step))
private theorem Print.writes{g} (hg:Print g) (numbers:∀f,Num f→Eval f):Writes g:=by
 induction hg with
 | fieldOf hf=>exact write_field (numbers _ hf)
 | nil=>
  intro ι v r d h w
  exact ignoreStep _
 | @append f g _ _ left right=>
  intro ι v r d h w
  simpa only[append_assoc] using
   seqC (right h w) (left h (fun i=>g (v i)++w i))
end Lang
namespace Lang
open BindTM
private theorem evaluate(f:Env→ℕ) (hf:Num f):Eval f:=by
 induction hf with
 | const n=>intro ι v r d h w; exact pushConst n _
 | var j=>exact loadReg j
 | add _ _ a b=>exact a.bin b Nat.add sumPair
 | sub _ _ a b=>exact a.bin b Nat.sub diffPair
 | mul _ _ a b=>exact a.bin b Nat.mul product
end Lang
namespace Gap
open BindTM
private def gap(u:Word) (m:ℕ) (w:Word):List (Option Bool):=
 u.map some++List.replicate m none++w.map some
private def Run{s:ℕ} (M:Machine s) (a b:List (Option Bool)) (t:ℕ):Prop:=
 ∃(k:ℕ) (z:BindTM.Cfg s),k≤t∧(BindTM.tick M)^[k] (some (TM0.init a))=some z∧
  TM0.step M z=none∧z.Tape=Tape.mk₁ b
end Gap
namespace Gap
open BindTM LoopTM
variable {ι:Type}
private theorem append_flag(b:ι→Bool)(x:ι→Word)(f:Bool→Word):
  PC (fun i=>b i::x i) (fun i=>x i++f (b i)):=by
 refine CondTM.by_head _ _ ?_ ?_
 ·let J:={i // (b i::x i).head?=some true}
  have hb (e:J):b e.val=true:=Option.some.inj e.property
  simp only[hb]
  exact seqC (CondTM.remove_flag (fun _=>true) (fun e:J=>x e.val))
   (CG.clean_wrap _ [] (f true))
 ·let J:={i // (b i::x i).head?≠some true}
  have hb (e:J):b e.val=false:=Bool.eq_false_iff.mpr fun he=>
   e.property (congrArg some he)
  simp only[hb]
  exact seqC (CondTM.remove_flag (fun _=>false) (fun e:J=>x e.val))
   (CG.clean_wrap _ [] (f false))
private theorem walk_step(k:ℕ)(l:ι→List ℕ)(hl:∀i,(l i).length=k)
  (b:ι→Bool) (r:ι→Word) (f:Bool→Word):
  PC (fun i=>(l i).flatMap field++b i::r i)
   (fun i=>(l i).flatMap field++(r i++f (b i))):=by
 have hp:=CondTM.peek k l (fun i=>b i::r i) hl
 have ha:=append_flag b (fun i=>(l i).flatMap field++b i::r i) f
 simp only[append_assoc,cons_append] at ha
 exact seqC hp (seqC ha
  (Reg.delAt k l hl b (fun i=>r i++f (b i))))
private theorem walk(k:ℕ)(l:ι→List ℕ)(hl:∀i,(l i).length=k)
  (x w:ι→Word) (f:Bool→Word):
  PC (fun i=>field (x i).length++((l i).flatMap field++(x i++w i)))
   (fun i=>(l i).flatMap field++(w i++(x i).flatMap f)):=by
 let n (i:ι):=(x i).length
 let tape (i:ι) (j:ℕ):=
  (l i).flatMap field++((x i).drop j++(w i++((x i).take j).flatMap f))
 have width:∃b q:ℕ,∀i,∀j<n i,(tape i j).length≤b*(n i+(tape i 0).length+1)^q:=by
  let B:=(f true).length+(f false).length
  have bound (s:Word):(s.flatMap f).length≤B*s.length:=by
   induction s with
   | nil=>simp
   | cons b s ih=>
    rw[flatMap_cons,length_append,length_cons,Nat.mul_succ]
    have:(f b).length≤B:=by cases b <;> unfold B <;> omega
    omega
  refine ⟨B+1,1,fun i j hj=>?_⟩
  have hb:=(bound ((x i).take j)).trans
   (Nat.mul_le_mul_left B (show ((x i).take j).length≤n i+(tape i 0).length+1 by
    rw[List.length_take]; omega))
  rw[pow_one,Nat.add_mul,one_mul]
  simp only[tape,n,List.drop_zero,List.take_zero,flatMap_nil,append_nil,
   length_append,List.length_drop] at hb ⊢
  omega
 have step:PC (fun e:Edge n=>field (n e.val.1-e.val.2)++tape e.val.1 e.val.2)
   (fun e=>field (n e.val.1-e.val.2)++tape e.val.1 (e.val.2+1)):=by
  let bit (e:Edge n):=(x e.val.1)[e.val.2]'e.property
  have hd (e:Edge n):(x e.val.1).drop e.val.2=
    bit e::(x e.val.1).drop (e.val.2+1):=
   List.drop_eq_getElem_cons e.property
  have ht (e:Edge n):(x e.val.1).take (e.val.2+1)=
    (x e.val.1).take e.val.2++[bit e]:=
   List.take_succ_eq_append_getElem e.property
  have h:=walk_step (k+1)
   (fun e:Edge n=>(n e.val.1-e.val.2)::l e.val.1)
   (fun e=>by simp[hl]) bit
   (fun e=>(x e.val.1).drop (e.val.2+1)++
    (w e.val.1++((x e.val.1).take e.val.2).flatMap f)) f
  simpa only[tape,hd,ht,List.flatMap_append,flatMap_cons,flatMap_nil,
   append_nil,append_assoc,cons_append] using h
 simpa only[tape,n,List.drop_zero,List.take_zero,flatMap_nil,append_nil,
  List.drop_length,List.take_length,nil_append] using Lang.countDn n tape width step
end Gap
namespace Gap
open BindTM Lang
variable {ι:Type}
private theorem wipe_regs(d:ℕ)(l:ι→List ℕ)(hl:∀i,(l i).length=d)(w:ι→Word):
  PC (fun i=>enc (l i) (w i)) w:=by
 induction d generalizing l with
 | zero=>
  have he (i:ι):l i=[]:=List.length_eq_zero_iff.mp (hl i)
  simp only[he,enc,flatMap_nil,nil_append]
  exact ignoreStep w
 | succ d ih=>
  have he (i:ι):enc (l i) (w i)=
    field ((l i).headD 0)++enc (l i).tail (w i):=by
   have hs:=hl i
   cases h:l i with
   | nil=>simp[h] at hs
   | cons a r=>simp[enc]
  simp only[he]
  exact seqC (wipe (fun i=>(l i).headD 0) (fun i=>enc (l i).tail (w i)))
   (ih (fun i=>(l i).tail) (fun i=>by simp[hl]))
private theorem print_regs(fs:List (Env→ℕ))(h:∀f∈fs,Num f):
  Print (fun v=>(fs.map (fun f=>f v)).flatMap field):=by
 induction fs with
 | nil=>exact Print.nil
 | cons f fs ih=>
  exact (Print.fieldOf (h f List.mem_cons_self)).append
   (ih (fun g hg=>h g (List.mem_cons_of_mem _ hg)))
private theorem regs(d:ℕ)(l:ι→List ℕ)(hl:∀i,(l i).length=d)(w:ι→Word)
  (fs:List (Env→ℕ)) (h:∀f∈fs,Num f):
  PC (fun i=>enc (l i) (w i))
   (fun i=>enc (fs.map (fun f=>f (l i))) (w i)):=by
 have frame:Frame l l d:=⟨hl,fun j=>⟨j,fun _=>rfl⟩,fun _=>le_rfl⟩
 have hw:=wipe_regs d l hl (fun i=>enc (fs.map (fun f:Env→ℕ=>f (l i))) (w i))
 exact seqC ((print_regs fs h).writes evaluate frame w) hw
end Gap
namespace Gap.Dup
open Reg (chain)
private abbrev State:=Fin 34
private abbrev Config:=TM0.Cfg (Option Bool) State
private abbrev Strip:=List (Option Bool)
private def tag(b:Bool) (q₀ q₁:State):State:=if b then q₁ else q₀
private def M:Machine 33:=fun q a=>
 match q.val with
 | 0=>some (1,.move .left)
 | 1=>some (2,.move .left)
 | 2=>some (3,.write (some false))
 | 3=>some (4,.move .right)
 | 4=>some (5,.move .right)
 | 5=>
  match a with
  | none=>some (20,.move .right)
  | some b=>some (tag b 6 7,.write none)
 | 6=>some (8,.move .left)
 | 7=>some (9,.move .left)
 | 8=>some (10,.write (some false))
 | 9=>some (11,.write (some true))
 | 10=>if a.isSome then some (10,.move .left) else some (12,.write (some true))
 | 11=>if a.isSome then some (11,.move .left) else some (13,.write (some true))
 | 12=>if a.isSome then some (12,.move .right) else some (14,.move .right)
 | 13=>if a.isSome then some (13,.move .right) else some (15,.move .right)
 | 14=>if a.isSome then some (14,.move .right) else some (16,.move .right)
 | 15=>if a.isSome then some (15,.move .right) else some (17,.move .right)
 | 16=>if a.isSome then some (16,.move .right) else some (18,.write (some false))
 | 17=>if a.isSome then some (17,.move .right) else some (18,.write (some true))
 | 18=>if a.isSome then some (18,.move .left) else some (19,.move .left)
 | 19=>if a.isSome then some (19,.move .left) else some (5,.move .right)
 | 20=>
  match a with
  | none=>some (30,.move .left)
  | some b=>some (tag b 21 22,.write none)
 | 21=>some (23,.move .left)
 | 22=>some (24,.move .left)
 | 23=>some (25,.move .left)
 | 24=>some (26,.move .left)
 | 25=>some (27,.write (some false))
 | 26=>some (27,.write (some true))
 | 27=>some (28,.move .right)
 | 28=>some (29,.move .right)
 | 29=>some (20,.move .right)
 | 30=>some (31,.move .left)
 | 31=>some (32,.move .left)
 | 32=>if a.isSome then some (32,.move .left) else some (33,.move .right)
 | _=>none
private def B(w:Word):Strip:=w.map some
private theorem bytes_append(u v:Word):B (u++v)=B u++B v:=
 map_append
private theorem bytes_cons(b:Bool) (u:Word):B (b::u)=some b::B u:=rfl
private def right(l r:Strip):Tape (Option Bool):=Tape.mk₂ l r
private def left(l r:Strip):Tape (Option Bool):=
 ⟨(ListBlank.mk l).head,(ListBlank.mk l).tail,ListBlank.mk r⟩
private theorem turn_left(l r:Strip):(right l r).move .left=left l r:=by
 simp only[right,left,Tape.mk₂,Tape.move,Tape.mk',ListBlank.cons_head_tail]
private theorem turn_right(l r:Strip):(left l r).move .right=right l r:=by
 rw[←turn_left,Tape.move_left_right]
private def R(q:State) (l r:Strip):Config:=⟨q,right l r⟩
private def L(q:State) (l r:Strip):Config:=⟨q,left l r⟩
private abbrev run:=Reg.run M
private theorem trim(q:State)(l r:Strip)(n:ℕ):
  R q l (r++List.replicate n none)=R q l r:=by
 have h:ListBlank.mk r=ListBlank.mk (r++List.replicate n none):=
  Quotient.sound (show BlankRel r (r++List.replicate n none) from Or.inl ⟨n,rfl⟩)
 unfold R right Tape.mk₂
 rw[←h]
private theorem moveL{q q':State}(l r:Strip)
  (h:M q (right l r).head=some (q',.move .left)):
  run (R q l r) (L q' l r) 1:=by
 change (M q (right l r).head).map _=_
 rw[h]
 change some (⟨q',(right l r).move .left⟩:Config)=_
 rw[turn_left]
 rfl
private theorem moveR{q q':State}(l r:Strip)
  (h:M q (left l r).head=some (q',.move .right)):
  run (L q l r) (R q' l r) 1:=by
 change (M q (left l r).head).map _=_
 rw[h]
 change some (⟨q',(left l r).move .right⟩:Config)=_
 rw[turn_right]
 rfl
private theorem scanL(q:State)(u:Word)(l r:Strip)
  (h:∀b:Bool,M q (some b)=some (q,.move .left)):
  run (L q (B u++l) r) (L q l (B u.reverse++r)) u.length:=by
 induction u generalizing r with
 | nil=>rfl
 | cons b u ih=>
  have hs:run (L q (B (b::u)++l) r) (L q (B u++l) (some b::r)) 1:=by
   change (M q (some b)).map _=_
   rw[h]
   rfl
  simpa only[reverse_cons,bytes_append,append_assoc,length_cons,
   Nat.one_add,show B [b]=[some b] from rfl,singleton_append]
   using chain hs (ih (some b::r))
private theorem scanR(q:State)(u:Word)(l r:Strip)
  (h:∀b:Bool,M q (some b)=some (q,.move .right)):
  run (R q l (B u++r)) (R q (B u.reverse++l) r) u.length:=by
 induction u generalizing l with
 | nil=>rfl
 | cons b u ih=>
  have hs:run (R q l (B (b::u)++r)) (R q (some b::l) (B u++r)) 1:=by
   change (M q (some b)).map _=_
   rw[h]
   rfl
  simpa only[reverse_cons,bytes_append,append_assoc,length_cons,
   Nat.one_add,show B [b]=[some b] from rfl,singleton_append]
   using chain hs (ih (some b::l))
private def prefixWord(p:Word):=field p.length++p
private def stage(p r:Word):Config:=
 R 5 (none::B (prefixWord p).reverse) (B r++none::B p)
private theorem begin_run(x:Word):run (R 0 [] (B x)) (stage [] x) 5:=by
 have h0:run (R 0 [] (B x)) (L 1 [] (B x)) 1:=moveL _ _ rfl
 have h1:run (L 1 [] (B x)) (R 5 [none,some false] (B x)) 4:=rfl
 change run _ (R 5 [none,some false] (B x++List.replicate 1 none)) _
 rw[trim]
 exact chain h0 h1
private theorem grow_left(u:Word)(b:Bool)(tail:Strip):
  run (R 5 (none::B u.reverse) (some b::tail))
   (R (tag b 14 15) (none::B (true::(u++[b])).reverse) tail)
   (2*u.length+8):=by
 have h0:run (R 5 (none::B u.reverse) (some b::tail))
   (L (tag b 10 11) (B (u++[b]).reverse) (none::tail)) 3:=by
  rw[List.reverse_append,bytes_append]
  cases b <;> rfl
 have h1:=scanL (tag b 10 11) (u++[b]).reverse [] (none::tail)
  (fun _=>by cases b <;> rfl)
 rw[append_nil,reverse_reverse,length_reverse] at h1
 have h2:run (L (tag b 10 11) [] (B (u++[b])++none::tail))
   (R (tag b 12 13) [] (B (true::(u++[b]))++none::tail)) 1:=by
  cases b <;> rfl
 have h3:=scanR (tag b 12 13) (true::(u++[b])) [] (none::tail)
  (fun _=>by cases b <;> rfl)
 rw[append_nil] at h3
 have h4:run (R (tag b 12 13) (B (true::(u++[b])).reverse) (none::tail))
   (R (tag b 14 15) (none::B (true::(u++[b])).reverse) tail) 1:=by
  cases b <;> rfl
 rw[show 2*u.length+8=3+(u++[b]).reverse.length+1+(true::(u++[b])).length+1 by
  simp only[length_reverse,length_append,length_cons,length_nil]; omega,
  length_reverse]
 exact chain (chain (chain (chain h0 h1) h2) h3) h4
private theorem grow_right(p r:Word)(b:Bool)(l:Strip):
  run (R (tag b 14 15) l (B r++none::B p))
   (L 19 (B r.reverse++l) (none::B (p++[b])))
   (r.length+2*p.length+4):=by
 have h0:=scanR (tag b 14 15) r l (none::B p) (fun _=>by cases b <;> rfl)
 have h1:run (R (tag b 14 15) (B r.reverse++l) (none::B p))
   (R (tag b 16 17) (none::(B r.reverse++l)) (B p)) 1:=by
  cases b <;> rfl
 have h2:=scanR (tag b 16 17) p (none::(B r.reverse++l)) []
  (fun _=>by cases b <;> rfl)
 rw[append_nil] at h2
 have h3:run (R (tag b 16 17) (B p.reverse++none::(B r.reverse++l)) [])
   (L 18 (B (p++[b]).reverse++none::(B r.reverse++l)) []) 1:=by
  rw[List.reverse_append,bytes_append,append_assoc]
  cases b <;> rfl
 have h4:=scanL 18 (p++[b]).reverse (none::(B r.reverse++l)) [] (fun _=>rfl)
 rw[reverse_reverse,append_nil,length_reverse] at h4
 have h5:run (L 18 (none::(B r.reverse++l)) (B (p++[b])))
   (L 19 (B r.reverse++l) (none::B (p++[b]))) 1:=by
  exact moveL (q:=18) (q':=19) (B r.reverse++l) (none::B (p++[b])) rfl
 rw[show r.length+2*p.length+4=
   r.length+1+p.length+1+(p++[b]).length+1 by
    simp only[length_append,length_cons,length_nil]; omega]
 exact chain (chain (chain (chain (chain h0 h1) h2) h3) h4) h5
private theorem prefix_snoc(p:Word)(b:Bool):
  prefixWord (p++[b])=true::(prefixWord p++[b]):=by
 simp only[prefixWord,field,length_append,length_cons,length_nil,
  List.replicate_succ,cons_append,append_assoc]
private theorem prefix_len(p:Word):(prefixWord p).length=2*p.length+1:=by
 simp only[prefixWord,field,length_append,length_replicate,
  length_cons,length_nil]
 omega
private theorem cycle(p r:Word)(b:Bool):
  run (stage p (b::r)) (stage (p++[b]) r)
   (6*p.length+2*r.length+15):=by
 let l:=none::B (prefixWord (p++[b])).reverse
 have h0:=grow_left (prefixWord p) b (B r++none::B p)
 rw[←prefix_snoc] at h0
 have h1:=grow_right p r b l
 have h2:=scanL 19 r.reverse l (none::B (p++[b])) (fun _=>rfl)
 rw[reverse_reverse,length_reverse] at h2
 have h3:run (L 19 l (B r++none::B (p++[b]))) (stage (p++[b]) r) 1:=rfl
 rw[show 6*p.length+2*r.length+15=
   (2*(prefixWord p).length+8)+(r.length+2*p.length+4)+r.length+1 by
    rw[prefix_len]; omega]
 exact chain (chain (chain h0 h1) h2) h3
private theorem rounds(p r:Word):
  run (stage p r) (stage (p++r) [])
   (6*p.length*r.length+4*r.length^2+11*r.length):=by
 induction r generalizing p with
 | nil=>rw[append_nil]; rfl
 | cons b r ih=>
  have h:=chain (cycle p r b) (ih (p++[b]))
  rw[append_assoc,singleton_append,length_append,List.length_singleton] at h
  rw[length_cons,show 6*p.length*(r.length+1)+4*(r.length+1)^2+11*(r.length+1)=
   6*p.length+2*r.length+15+(6*(p.length+1)*r.length+4*r.length^2+11*r.length) by ring]
  exact h
private theorem slide(p:Word)(l:Strip):
  run (R 20 (none::none::l) (B p))
   (R 20 (none::none::(B p.reverse++l)) []) (7*p.length):=by
 induction p generalizing l with
 | nil=>rfl
 | cons b p ih=>
  have hs:run (R 20 (none::none::l) (B (b::p)))
    (R 20 (none::none::some b::l) (B p)) 7:=by
   cases b <;> rfl
  rw[reverse_cons,bytes_append,append_assoc,
    length_cons,show 7*(p.length+1)=7+7*p.length by omega]
  exact chain hs (ih (some b::l))
private theorem rewind(u:Word):
  run (R 20 (none::none::B u.reverse) []) (R 33 [] (B u)) (u.length+4):=by
 have h0:run (R 20 (none::none::B u.reverse) [])
   (L 30 (none::none::B u.reverse) []) 1:=moveL _ _ rfl
 have h1:run (L 30 (none::none::B u.reverse) [])
   (L 32 (B u.reverse) [none,none]) 2:=rfl
 have h2:=scanL 32 u.reverse [] [none,none] (fun _=>rfl)
 rw[append_nil,reverse_reverse,length_reverse] at h2
 have h3:run (L 32 [] (B u++[none,none])) (R 33 [] (B u++[none,none])) 1:=
  moveR _ _ rfl
 rw[←trim 33 [] (B u) 2,show u.length+4=1+2+u.length+1 by omega]
 exact chain (chain (chain h0 h1) h2) h3
private theorem finish(p:Word):
  run (stage p []) (R 33 [] (B (prefixWord p++p))) (10*p.length+6):=by
 have h0:run (stage p []) (R 20 (none::none::B (prefixWord p).reverse) (B p)) 1:=rfl
 have h1:=slide p (B (prefixWord p).reverse)
 rw[←bytes_append,←List.reverse_append] at h1
 rw[show 10*p.length+6=1+7*p.length+((prefixWord p++p).length+4) by
    rw[length_append,prefix_len]; omega]
 exact chain (chain h0 h1) (rewind (prefixWord p++p))
private theorem exact_run(x:Word):
  run (TM0.init (x.map some)) (R 33 [] (B (field x.length++x++x)))
   (4*x.length^2+21*x.length+11):=by
 have hr:=rounds [] x
 rw[nil_append,length_nil] at hr
 rw[show 4*x.length^2+21*x.length+11=
   5+(6*0*x.length+4*x.length^2+11*x.length)+(10*x.length+6) by ring]
 exact chain (chain (begin_run x) hr) (finish x)
private theorem dup{ι:Type}(x:ι→Word):
  BindTM.PC x (fun i=>field (x i).length++x i++x i):=by
 refine ⟨33,M,11,2,fun i=>⟨_,_,?_,exact_run (x i),rfl,rfl⟩⟩
 nlinarith [Nat.zero_le (x i).length]
end Gap.Dup
namespace Gap.Head
open BindTM
private theorem mark{ι:Type}(x:ι→Word):
  PC x (fun i=>field (x i).length++x i):=by
 have h:=Reg.copy 0 (fun _=>[]) (fun _=>rfl)
  (fun i=>(x i).length) (fun i=>x i++x i)
 have g:=walk 1 (fun i=>[(x i).length]) (fun _=>rfl) x x (fun _=>[])
 have a:=Dup.dup x
 have e (w:Word):w.flatMap (fun _=>([]:Word))=[]:=by
  induction w <;> simp_all only [flatMap_nil,flatMap_cons,nil_append]
 simp only[flatMap_cons,flatMap_nil,nil_append,append_nil,append_assoc,e] at a h g
 exact seqC a (seqC h g)
end Gap.Head
namespace PairCodec
private def pack(x:Word):Word:=x.flatMap (fun b=>[true,b])
private theorem pack_length(x:Word):(pack x).length=2*x.length:=by
 induction x with
 | nil=>rfl
 | cons b x ih=>
  change (true::b::pack x).length=_
  rw[length_cons,length_cons,length_cons,ih]
  omega
namespace Decode
private abbrev State:=Fin 12
private abbrev Config:=TM0.Cfg (Option Bool) State
private abbrev Cells:=List (Option Bool)
private def push(c:Option Bool):State:=
 match c with
 | none=>3
 | some false=>4
 | some true=>5
private def carry(b:Bool):State:=if b then 7 else 6
private def shift(c a:Option Bool):Option (State×TM0.Stmt (Option Bool)):=
 some (match a with | none=>8 | some b=>carry b,.write c)
private def M:Machine 11:=fun q a=>
 match q.val with
 | 0=>if a.isSome then some (1,.write none) else some (9,.move .left)
 | 1=>some (2,.move .left)
 | 2=>if a.isSome then some (2,.move .left) else some (3,.move .right)
 | 3=>shift none a
 | 4=>shift (some false) a
 | 5=>shift (some true) a
 | 6=>some (4,.move .right)
 | 7=>some (5,.move .right)
 | 8=>some (11,.move .right)
 | 9=>if a.isSome then some (9,.move .left) else some (10,.move .right)
 | 10=>none
 | _=>some (0,.move .right)
private abbrev tick(v:Option Config):=v.bind (TM0.step M)
private def run(x y:Config) (k:ℕ):Prop:=tick^[k] (some x)=some y
private theorem chain{x y z:Config}{i j:ℕ}(h:run x y i)(g:run y z j):
  run x z (i+j):=by
 unfold run at*
 rw[Nat.add_comm,Function.iterate_add_apply,h,g]
private def pos(q:State) (l r:Cells):Config:=⟨q,Tape.mk₂ l r⟩
private def back(q:State) (l:Word) (r:Cells):Config:=
 ⟨q,⟨(ListBlank.mk (l.map some)).head,(ListBlank.mk (l.map some)).tail,ListBlank.mk r⟩⟩
private theorem enter_left(q v:State)(l:Word)(r:Cells)
  (h:M q (ListBlank.mk r).head=some (v,.move .left)):
  run (pos q (l.map some) r) (back v l r) 1:=by
 change (M q (ListBlank.mk r).head).map _=_
 rw[h]
 change some (⟨v,(Tape.mk₂ (l.map some) r).move .left⟩:Config)=_
 simp only[Tape.mk₂,Tape.move,Tape.mk',ListBlank.cons_head_tail,back]
private theorem scan_left(v w:State)(l:Word)(r:Cells)
  (hs:∀b,M v (some b)=some (v,.move .left))
  (he:M v none=some (w,.move .right)):
  run (back v l r) (pos w [] (l.reverse.map some++r)) (l.length+1):=by
 induction l generalizing r with
 | nil=>
  change run (back v [] r) (pos w [] r) 1
  change (M v none).map _=_
  rw[he]
  change some (⟨w,(back v [] r).Tape.move .right⟩:Config)=_
  simp only[back,pos,Tape.move,Tape.mk₂,Tape.mk',map_nil,ListBlank.cons_head_tail]
 | cons b l ih=>
  have h:run (back v (b::l) r) (back v l (some b::r)) 1:=by
   change (M v (some b)).map _=_
   rw[hs]
   rfl
  simpa only[reverse_cons,map_append,map_cons,map_nil,append_assoc,
   singleton_append,length_cons,Nat.one_add] using chain h (ih (some b::r))
private theorem compress(x:Word)(c:Option Bool)(l r:Cells):
  run (pos (push c) l (x.map some++none::r))
   (pos 11 (x.reverse.map some++c::l) r) (2*x.length+2):=by
 induction x generalizing c l with
 | nil=>
  cases c with
  | none=>rfl
  | some b=>cases b <;> rfl
 | cons b x ih=>
  have step:run (pos (push c) l ((b::x).map some++none::r))
    (pos (push (some b)) (c::l) (x.map some++none::r)) 2:=by
   cases c with
   | none=>cases b <;> rfl
   | some d=>cases d <;> cases b <;> rfl
  rw[length_cons,show 2*(x.length+1)+2=2+(2*x.length+2) by omega]
  simpa only[reverse_cons,map_append,map_cons,map_nil,append_assoc,
   singleton_append] using chain step (ih (some b) (c::l))
private theorem trim_blank(l:Cells):ListBlank.mk (l++[none])=ListBlank.mk l:=by
 have h:ListBlank.mk ([none]:Cells)=ListBlank.mk []:=
  ListBlank.cons_head_tail (ListBlank.mk [])
 rw[←ListBlank.append_mk,h,ListBlank.append_mk,append_nil]
private def stage(l x:Word):=pos 0 (l.map some) ((pack x).map some)
private theorem shrink(l x:Word)(b:Bool):
  run (stage l (b::x)) (stage (b::l) x) (3*l.length+6):=by
 let r:=some b::(pack x).map some
 have erase:run (stage l (b::x)) (pos 1 (l.map some) (none::r)) 1:=rfl
 have start:=enter_left 1 2 l (none::r) rfl
 have scan:=scan_left 2 3 l (none::r) (fun _=>rfl) rfl
 have slide:=compress l.reverse none [] r
 rw[reverse_reverse,length_reverse] at slide
 have he:pos 11 (l.map some++[none]) r=pos 11 (l.map some) r:=by
  unfold pos Tape.mk₂
  rw[trim_blank]
 rw[he] at slide
 have last:run (pos 11 (l.map some) r) (stage (b::l) x) 1:=rfl
 rw[show 3*l.length+6=1+1+(l.length+1)+(2*l.length+2)+1 by omega]
 exact chain (chain (chain (chain erase start) scan) slide) last
private theorem process(l x:Word):
  ∃k,2*k=6*l.length*x.length+3*x.length^2+9*x.length∧
   run (stage l x) (stage (x.reverse++l) []) k:=by
 induction x generalizing l with
 | nil=>exact ⟨0,by simp,rfl⟩
 | cons b x ih=>
  obtain ⟨k,hk,h⟩:=ih (b::l)
  refine ⟨3*l.length+6+k,?_,?_⟩
  ·rw[length_cons] at hk ⊢
   rw[Nat.mul_add 2 _ k,hk]
   ring
  ·simpa only[reverse_cons,append_assoc,singleton_append] using
    chain (shrink l x b) h
private theorem exact_run(x:Word):
  ∃k,2*k=3*x.length^2+11*x.length+4∧
   run (TM0.init ((pack x).map some)) (pos 10 [] (x.map some)) k:=by
 obtain ⟨k,hk,h⟩:=process [] x
 simp only[append_nil,length_nil,Nat.mul_zero,Nat.zero_mul,Nat.zero_add] at hk h
 have h0:=enter_left 0 9 x.reverse [] rfl
 have h1:=scan_left 9 10 x.reverse [] (fun _=>rfl) rfl
 rw[reverse_reverse,length_reverse,append_nil] at h1
 refine ⟨k+1+(x.length+1),?_,chain (chain h h0) h1⟩
 omega
private theorem clean(x:Word):BindTM.Clean M (pack x) x (2*((pack x).length+1)^2):=by
 obtain ⟨k,hk,hr⟩:=exact_run x
 refine ⟨k,_,?_,hr,rfl,rfl⟩
 rw[pack_length,show 2*(2*x.length+1)^2=8*x.length^2+8*x.length+2 by ring]
 omega
end Decode
private theorem decode:BindTM.PC (fun x:Word=>x.flatMap (fun b=>[true,b])) id:=
 ⟨11,Decode.M,2,2,Decode.clean⟩
private theorem encode_family{ι:Type}(x:ι→Word):
  BindTM.PC x (fun i=>pack (x i)):=by
 have h:=Gap.walk 0 (fun _=>[]) (fun _=>rfl) x (fun _=>[]) (fun b=>[true,b])
 simp only[flatMap_nil,nil_append,append_nil] at h
 exact BindTM.seqC (Gap.Head.mark x) h
private theorem decode_family{ι:Type}(x:ι→Word):
  BindTM.PC (fun i=>pack (x i)) x:=
 ⟨11,Decode.M,2,2,fun i=>Decode.clean (x i)⟩
end PairCodec
namespace PairSim
private abbrev A:=Option Bool
private abbrev B:=ListBlank A
private abbrev Q(s:ℕ):=Fin 17×Fin (s+1)
private abbrev PairCfg(s:ℕ):=TM0.Cfg A (Q s)
variable {s:ℕ}
private def tag(a:A):=a.map (fun _=>true)
private def encode(x:Word):Word:=x.flatMap (fun b=>[true,b])
private def renc(r:B):B:=r.flatMap (fun a=>[tag a,a]) ⟨2,rfl⟩
private def lenc(l:List A):B:=ListBlank.mk (l.flatMap (fun a=>[a,some true]))
private theorem rcons(r:B)(a:A):
  renc (r.cons a)=((renc r).cons a).cons (tag a):=by
 rw[renc,ListBlank.cons_flatMap]
 rfl
private theorem rsplit(r:B):
  renc r=((renc r.tail).cons r.head).cons (tag r.head):=by
 rw[←rcons,ListBlank.cons_head_tail]
private theorem rword(x:Word):renc (ListBlank.mk (x.map some))=
  ListBlank.mk ((encode x).map some):=by
 induction x with
 | nil=>rfl
 | cons b x ih=>
  change renc ((ListBlank.mk (x.map some)).cons (some b))=_
  rw[rcons,ih]
  rfl
private def machine(M:Machine s):TM0.Machine A (Q s):=fun ⟨p,q⟩ a=>
 match p.val with
 | 0=>some ((1,q),.move .right)
 | 1=>
  match M q a with
  | none=>some ((8,q),.move .left)
  | some (j,.write b)=>some ((1,j),.write b)
  | some (j,.move .left)=>some ((if a.isSome then 2 else 3,j),.move .left)
  | some (j,.move .right)=>some ((4,j),.move .left)
 | 2=>some ((6,q),.write (some true))
 | 3=>some ((6,q),.write none)
 | 4=>some ((5,q),.write (some true))
 | 5=>some ((7,q),.move .right)
 | 6=>some ((1,q),.move .left)
 | 7=>some ((0,q),.move .right)
 | 8=>some ((9,q),.write (some true))
 | 9=>some ((10,q),.move .left)
 | 10=>some ((11,q),.write none)
 | 11=>some ((12,q),.move .left)
 | 12=>if a.isSome then some ((9,q),.write none) else some ((13,q),.move .right)
 | 13=>if a.isSome then some ((14,q),.move .right) else some ((13,q),.move .right)
 | 14=>some ((if a.isSome then 15 else 16,q),.move .left)
 | 16=>some ((15,q),.write none)
 | _=>none
private def cfg(q:Fin (s+1)) (a:A) (l:List A) (u:A) (r:B):PairCfg s:=
 ⟨(1,q),a,(lenc l).cons u,renc r⟩
private def run(M:Machine s) (x y:PairCfg s) (k:ℕ):Prop:=
 (fun o=>Option.bind o (TM0.step (machine M)))^[k] (some x)=some y
variable (M:Machine s)(q j:Fin (s+1))(a:A)(l:List A)(u:A)(r:B)
private theorem chain{x y z:PairCfg s}{k t:ℕ}(h:run M x y k)(g:run M y z t):
  run M x z (k+t):=by
 unfold run at*
 rw[Nat.add_comm k t,Function.iterate_add_apply,h,g]
private theorem write(b:A)(h:M q a=some (j,.write b)):
  run M (cfg q a l u r) (cfg j b l u r) 1:=by
 change (machine M (1,q) a).map _=_
 simp only[machine,h]
 rfl
private theorem right(h:M q a=some (j,.move .right)):
  run M (cfg q a l u r) (cfg j r.head (a::l) (tag r.head) r.tail) 5:=by
 unfold run cfg
 rw[rsplit r]
 revert r
 intro r
 refine r.induction_on ?_
 intro r
 simp only[Function.iterate_succ_apply,Function.iterate_zero_apply,Option.bind_some,
  TM0.step,machine,h,Tape.move,Tape.write]
 rfl
private theorem left(h:M q a=some (j,.move .left)):
  ∃b v,ListBlank.mk l=(ListBlank.mk l.tail).cons b∧
  run M (cfg q a l u r) (cfg j b l.tail v (r.cons a)) 3:=by
 cases l with
 | nil=>
  refine ⟨none,none,?_,?_⟩
  ·exact (ListBlank.cons_head_tail (ListBlank.mk ([]:List A))).symm
  have e:(lenc []).cons none=lenc []:=ListBlank.cons_head_tail (ListBlank.mk ([]:List A))
  unfold run cfg
  rw[rcons,List.tail_nil,e]
  cases a <;> simp only[Function.iterate_succ_apply,Function.iterate_zero_apply,
   Option.bind_some,TM0.step,machine,h,Tape.move,Tape.write] <;> rfl
 | cons b l=>
  refine ⟨b,some true,rfl,?_⟩
  unfold run cfg
  rw[rcons]
  cases a <;> simp only[Function.iterate_succ_apply,Function.iterate_zero_apply,
   Option.bind_some,TM0.step,machine,h,Tape.move,Tape.write] <;> rfl
private theorem simulate(x:Word)(k:ℕ)(z:BindTM.Cfg s)
  (e:(BindTM.tick M)^[k] (some (TM0.init (x.map some)))=some z):
  ∃(d:ℕ) (w:List A) (v:A),d≤5*k+1∧w.length≤k∧
  ListBlank.mk w=z.Tape.left∧
  run M (TM0.init ((encode x).map some)) (cfg z.q z.Tape.head w v z.Tape.right) d:=by
 induction k generalizing z with
 | zero=>
  simp only[Function.iterate_zero_apply,Option.some.injEq] at e
  subst z
  refine ⟨1,[],tag (ListBlank.mk (x.map some)).head,by decide,by decide,rfl,?_⟩
  unfold TM0.init Tape.mk₁ Tape.mk₂
  rw[←rword,rsplit]
  cases x <;> rfl
 | succ k ih=>
  rw[Function.iterate_succ_apply'] at e
  cases ht:(BindTM.tick M)^[k] (some (TM0.init (x.map some))) with
  | none=>rw[ht] at e; change (none:Option (BindTM.Cfg s))=some z at e; cases e
  | some y=>
   obtain ⟨d,w,v,hd,hw,hl,hr⟩:=ih y ht
   rw[ht] at e
   change TM0.step M y=some z at e
   simp only[TM0.step,Option.map_eq_some_iff] at e
   rcases e with ⟨⟨j,u⟩,h,rfl⟩
   cases u with
   | write b=>exact ⟨d+1,w,v,by omega,by omega,hl,chain M hr (write M _ _ _ _ _ _ b h)⟩
   | move dir=>
    cases dir with
    | right=>
     refine ⟨d+5,y.Tape.head::w,tag y.Tape.right.head,by omega,by simp; omega,?_,
      chain M hr (right M _ _ _ _ _ _ h)⟩
     change (ListBlank.mk w).cons _=y.Tape.left.cons _
     rw[hl]
    | left=>
     obtain ⟨b,t,he,hs⟩:=left M y.q j y.Tape.head w v y.Tape.right h
     have hb:y.Tape.left.head=b:=by rw[←hl,he,ListBlank.head_cons]
     refine ⟨d+3,w.tail,t,by omega,by simp; omega,?_,?_⟩
     ·change ListBlank.mk w.tail=y.Tape.left.tail
      rw[←hl,he,ListBlank.tail_cons]
     ·change run M _ (cfg j y.Tape.left.head w.tail t (y.Tape.right.cons y.Tape.head)) _
      rw[hb]
      exact chain M hr hs
private def pad:ℕ→B→B
 | 0,b=>b
 | n+1,b=>(pad n b).cons none
private theorem pad_step(n:ℕ) (b:B):pad n (b.cons none)=pad (n+1) b:=by
 induction n with
 | zero=>rfl
 | succ n ih=>exact congrArg (ListBlank.cons none) ih
private def atHead(p:Fin 17) (q:Fin (s+1)) (l:B) (r:B):PairCfg s:=⟨(p,q),Tape.mk' l r⟩
private def emp:B:=ListBlank.mk []
private theorem clear(b:B):
  run M (atHead 9 q (lenc l) b) (atHead 13 q emp (pad (2*l.length+1) b)) (4*l.length+4):=by
 induction l generalizing b with
 | nil=>
  have h:emp.cons none=emp:=ListBlank.cons_head_tail emp
  obtain ⟨v,d,rfl⟩:=ListBlank.exists_cons b
  refine d.induction_on ?_
  intro w
  change run M _ (atHead 13 q emp ((ListBlank.mk (v::w)).cons none)) 4
  rw[show atHead 13 q emp ((ListBlank.mk (v::w)).cons none)=
    atHead 13 q (emp.cons none) ((ListBlank.mk (v::w)).cons none) by rw[h]]
  unfold run
  rfl
 | cons a l ih=>
  have h:run M (atHead 9 q (lenc (a::l)) b)
    (atHead 9 q (lenc l) ((b.cons none).cons none)) 4:=by
   obtain ⟨v,d,rfl⟩:=ListBlank.exists_cons b
   refine d.induction_on ?_
   intro w
   unfold run
   rfl
  have H:=chain M h (ih ((b.cons none).cons none))
  rw[pad_step,pad_step] at H
  rw[length_cons,show 2*(l.length+1)+1=2*l.length+1+1+1 by omega,
   show 4*(l.length+1)+4=4+(4*l.length+4) by omega]
  exact H
private theorem sweep(b:B)(n:ℕ):
  run M (atHead 13 q emp (pad n b)) (atHead 13 q emp b) n:=by
 induction n with
 | zero=>unfold run; rfl
 | succ n ih=>
  have one:run M (atHead 13 q emp (pad (n+1) b)) (atHead 13 q emp (pad n b)) 1:=by
   rw[pad]
   generalize pad n b=c
   have e:emp.cons none=emp:=ListBlank.cons_head_tail emp
   refine c.induction_on ?_
   intro w
   rw[show atHead 13 q emp (ListBlank.mk w)=
    atHead 13 q (emp.cons none) (ListBlank.mk w) by rw[e]]
   unfold run
   rfl
  rw[show n+1=1+n by omega] at*
  exact chain M one ih
private theorem finish(h:M q a=none):
  ∃k,k≤6*l.length+11∧
   run M (cfg q a l u r) (atHead 15 q emp (renc (r.cons a))) k:=by
 let b:=((renc r).cons a).cons (some true)
 have ini:run M (cfg q a l u r) (atHead 9 q (lenc l) b) 2:=by
  unfold run cfg b
  generalize renc r=c
  refine c.induction_on ?_
  intro w
  simp only[Function.iterate_succ_apply,Function.iterate_zero_apply,Option.bind_some,
   TM0.step,machine,h,Tape.move,Tape.write]
  rfl
 have t:=chain M (chain M ini (clear M q l b)) (sweep M q b (2*l.length+1))
 have last:∃k,k≤3∧run M (atHead 13 q emp b) (atHead 15 q emp (renc (r.cons a))) k:=by
  unfold b run
  rw[rcons]
  generalize renc r=w
  refine w.induction_on ?_
  intro w
  cases a with
  | none=>exact ⟨3,by decide,rfl⟩
  | some a=>exact ⟨2,by decide,rfl⟩
 obtain ⟨d,hd,hf⟩:=last
 exact ⟨_,by omega,chain M t hf⟩
private def labels(s:ℕ):Q s ≃ Fin (17*s+16+1):=
 finProdFinEquiv.trans (finCongr (by omega))
private theorem labels_zero:labels s default=0:=by
 apply Fin.ext
 change (0+(s+1)*0:ℕ)=0
 simp
private def linear:Machine (17*s+16):=fun i b=>
 (machine M ((labels s).symm i) b).map fun ju=>(labels s ju.1,ju.2)
private def relabel(x:PairCfg s):BindTM.Cfg (17*s+16):=⟨labels s x.q,x.Tape⟩
private theorem one_tick(z:PairCfg s):
  BindTM.tick (linear M) (some (relabel z))=(TM0.step (machine M) z).map relabel:=by
 rcases z with ⟨p,T⟩
 simp only[BindTM.tick,Option.bind_some,relabel,TM0.step,linear,Equiv.symm_apply_apply]
 cases h:machine M p T.head with
 | none=>rfl
 | some ju=>rcases ju with ⟨j,u⟩; cases u <;> rfl
private theorem run_linear(x y:PairCfg s)(k:ℕ)(h:run M x y k):
  (BindTM.tick (linear M))^[k] (some (relabel x))=some (relabel y):=by
 let f:=fun o=>Option.bind o (TM0.step (machine M))
 have H:∀i,(BindTM.tick (linear M))^[i] (some (relabel x))=
   (f^[i] (some x)).map relabel:=by
  intro i
  induction i with
  | zero=>rfl
  | succ i ih=>
   rw[Function.iterate_succ_apply',Function.iterate_succ_apply' f,ih]
   cases e:f^[i] (some x) with
   | none=>rfl
   | some z=>exact one_tick M z
 rw[H]
 change f^[k] (some x)=some y at h
 rw[h]
 rfl
private theorem cleans(x y:Word)(t:ℕ)(h:OutputsWithin M x y t):
  BindTM.Clean (linear M) (encode x) (encode y) (11*t+12):=by
 obtain ⟨z,⟨⟨⟨k,he⟩,hk⟩⟩,hh,hy⟩:=h
 change k≤t at hk
 obtain ⟨d,w,v,hd,hw,_,hr⟩:=simulate M x k z he
 have halt:M z.q z.Tape.head=none:=by
  simpa only[TM0.step,Option.map_eq_none_iff] using hh
 obtain ⟨j,hj,hf⟩:=finish M _ _ w v z.Tape.right halt
 change z.Tape.right.cons z.Tape.head=ListBlank.mk (y.map some) at hy
 rw[hy,rword] at hf
 have rr:=run_linear M _ _ _ (chain M hr hf)
 have init:relabel (TM0.init ((encode x).map some):PairCfg s)=
   TM0.init ((encode x).map some):=by
  unfold relabel TM0.init
  rw[labels_zero]
  rfl
 rw[init] at rr
 refine ⟨d+j,_,by omega,rr,?_,rfl⟩
 change BindTM.tick (linear M) (some (relabel _))=none
 rw[one_tick]
 rfl
private theorem encoded_clean{ι:Type}{x y:ι→Word}(h:PolyTransduces x y):
  BindTM.PC (fun i=>encode (x i)) (fun i=>encode (y i)):=by
 obtain ⟨s,N,a,p,ht⟩:=h
 refine ⟨_,linear N,11*a+12,p,fun i=>?_⟩
 obtain ⟨k,z,hk,he,hh,hy⟩:=cleans N _ _ _ (ht i)
 refine ⟨k,z,?_,he,hh,hy⟩
 have hp:(x i).length+1≤(encode (x i)).length+1:=by
  change (x i).length+1≤(PairCodec.pack (x i)).length+1
  rw[PairCodec.pack_length]
  omega
 have ha:=Nat.pow_le_pow_left hp p
 have hb:1≤((encode (x i)).length+1)^p:=Nat.one_le_pow _ _ (Nat.succ_pos _)
 rw[Nat.add_mul,Nat.mul_assoc]
 exact le_trans hk (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha))
  (by simpa only[Nat.mul_one] using (Nat.mul_le_mul_left 12 hb)))
private theorem clean{ι:Type}{x y:ι→Word}(h:PolyTransduces x y):
  BindTM.PC x y:=
 BindTM.seqC (BindTM.seqC (PairCodec.encode_family x) (encoded_clean h))
  (PairCodec.decode_family y)
end PairSim
namespace Gap
open BindTM
private abbrev Store:=Tape (Option Bool)
private def Framed(a b:Store) (n:ℕ) (w:Word):Prop:=
 (∀i:ℤ,i<n→b.nth i=a.nth i)∧
 (∀j:ℕ,b.nth ((n+j:ℕ):ℤ)=(w.map some).getI j)
private theorem Framed.head{a b n w}(h:Framed a b n w)(hn:1≤n):
  b.head=a.head:=h.1 0 (by omega)
private theorem Framed.unique{a b c n w}(h:Framed a b n w)(g:Framed a c n w):
  b=c:=by
 have he (i:ℤ):b.nth i=c.nth i:=by
  by_cases hi:i<n
  ·rw[h.1 i hi,g.1 i hi]
  ·have e:i=((n+(i.toNat-n):ℕ):ℤ):=by omega
   rw[e,h.2,g.2]
 rw[←Tape.mk'_left_right₀ b,←Tape.mk'_left_right₀ c]
 congr 1
 ·exact ListBlank.ext fun j=>he (Int.negSucc j)
 ·apply ListBlank.ext
  intro j
  rw[Tape.right₀_nth,Tape.right₀_nth,he]
private theorem gap_framed(u:Word)(m:ℕ)(w:Word):
  Framed (Tape.mk₁ (u.map some)) (Tape.mk₁ (gap u m w)) (u.length+m) w:=by
 let l:=u.map some++List.replicate m none
 have hl:l.length=u.length+m:=by simp[l]
 have nth (x:List (Option Bool)) (i:ℕ):(Tape.mk₁ x).nth i=x.getI i:=by
  rw[Tape.mk₁,Tape.mk₂,Tape.mk'_nth_nat,ListBlank.nth_mk]
 constructor
 ·intro i hi
  cases i with
  | negSucc n=>rfl
  | ofNat n=>
   change (n:ℤ)<((u.length+m:ℕ):ℤ) at hi
   change (Tape.mk₁ (l++w.map some)).nth (n:ℤ)=(Tape.mk₁ (u.map some)).nth (n:ℤ)
   rw[nth,nth,List.getI_append _ _ _ (by omega)]
   by_cases h:n<(u.map some).length
   ·exact List.getI_append _ _ _ h
   ·have h':(u.map some).length≤n:=by omega
    have he:n-(u.map some).length<(List.replicate m (none:Option Bool)).length:=by
     simp only[List.length_map,length_replicate] at*
     omega
    unfold l
    rw[List.getI_append_right _ _ _ h',List.getI_eq_default _ h',
     List.getI_eq_getElem _ he,List.getElem_replicate]
    rfl
 ·intro j
  change (Tape.mk₁ (l++w.map some)).nth ((u.length+m+j:ℕ):ℤ)=_
  rw[nth,List.getI_append_right _ _ _ (by omega),hl,Nat.add_sub_cancel_left]
private theorem Framed.left{a b n w}(h:Framed a b n w):
  Framed (a.move .left) (b.move .left) (n+1) w:=by
 constructor
 ·intro i hi
  rw[Tape.move_left_nth,Tape.move_left_nth,h.1 _ (by omega)]
 ·intro j
  rw[Tape.move_left_nth,show ((n+1+j:ℕ):ℤ)-1=((n+j:ℕ):ℤ) by omega,h.2]
private theorem Framed.right{a b n w}(h:Framed a b n w)(hn:1≤n):
  Framed (a.move .right) (b.move .right) (n-1) w:=by
 constructor
 ·intro i hi
  rw[Tape.move_right_nth,Tape.move_right_nth,h.1 _ (by omega)]
 ·intro j
  rw[Tape.move_right_nth,show ((n-1+j:ℕ):ℤ)+1=((n+j:ℕ):ℤ) by omega,h.2]
private theorem Framed.write{a b n w}(h:Framed a b n w)(hn:1≤n)(x:Option Bool):
  Framed (a.write x) (b.write x) n w:=by
 constructor
 ·intro i hi
  rw[Tape.write_nth,Tape.write_nth,h.1 _ hi]
 ·intro j
  rw[Tape.write_nth,ite_eq_right (by omega),h.2]
variable {s:ℕ}
private theorem frame_step(M:Machine s)(z z':Cfg s)(b:Store)(n:ℕ)(w:Word)
  (h:Framed z.Tape b n w) (hn:1≤n) (he:TM0.step M z=some z'):
  ∃n' b',n≤n'+1∧n'≤n+1∧Framed z'.Tape b' n' w∧
   TM0.step M ⟨z.q,b⟩=some ⟨z'.q,b'⟩:=by
 simp only[TM0.step,Option.map_eq_some_iff] at he
 rcases he with ⟨⟨q,act⟩,hq,rfl⟩
 cases act with
 | write x=>
  refine ⟨n,b.write x,by omega,by omega,h.write hn x,?_⟩
  simp only[TM0.step,h.head hn,hq]
  rfl
 | move d=>
  cases d with
  | left=>
   refine ⟨n+1,b.move .left,by omega,le_rfl,h.left,?_⟩
   simp only[TM0.step,h.head hn,hq]
   rfl
  | right=>
   refine ⟨n-1,b.move .right,by omega,by omega,h.right hn,?_⟩
   simp only[TM0.step,h.head hn,hq]
   rfl
private theorem frame_steps(M:Machine s)(u w:Word)(m k:ℕ)(z:Cfg s)
  (he:(tick M)^[k] (some (TM0.init (u.map some)))=some z) (hm:k≤u.length+m):
  ∃n b,u.length+m≤n+k∧n≤u.length+m+k∧Framed z.Tape b n w∧
   (tick M)^[k] (some (TM0.init (gap u m w)))=some ⟨z.q,b⟩:=by
 induction k generalizing z with
 | zero=>
  simp only[Function.iterate_zero_apply,Option.some.injEq] at he
  subst z
  exact ⟨u.length+m,_,by omega,by omega,gap_framed u m w,rfl⟩
 | succ k ih=>
  rw[Function.iterate_succ_apply'] at he ⊢
  cases hz:(tick M)^[k] (some (TM0.init (u.map some))) with
  | none=>
   rw[hz] at he
   change (none:Option (Cfg s))=some z at he
   cases he
  | some y=>
   rw[hz] at he
   obtain ⟨n,b,lo,hi,hb,hr⟩:=ih y hz (by omega)
   obtain ⟨n',b',lo',hi',hb',hs⟩:=frame_step M y z b n w hb (by omega) he
   refine ⟨n',b',by omega,by omega,hb',?_⟩
   rw[hr]
   exact hs
private theorem splice{s:ℕ}(M:Machine s)(u v w:Word)(t m:ℕ)
  (h:BindTM.Clean M u v t) (hm:2*t+1≤m):
  ∃d,1≤d∧d≤u.length+m+t∧Run M (gap u m w) (gap v d w) t:=by
 have hv:=CB.output_bound M u v t (forget h)
 obtain ⟨k,z,hk,he,hh,ht⟩:=h
 obtain ⟨n,b,lo,hi,hb,hr⟩:=frame_steps M u w m k z he (by omega)
 let d:=n-v.length
 have hd:1≤d:=by unfold d; omega
 refine ⟨d,hd,by unfold d; omega,k,⟨z.q,b⟩,hk,hr,?_,?_⟩
 ·have eq:b.head=z.Tape.head:=hb.head (by omega)
  have stop:M z.q z.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hh
  simp only[TM0.step,eq,stop,Option.map_none]
 ·have hf:=gap_framed v d w
  rw[show v.length+d=n by unfold d; omega,←ht] at hf
  exact hb.unique hf
end Gap
namespace Gap.Close
open BindTM
open Reg (run chain)
private abbrev Cells:=List (Option Bool)
private def R(q:Fin 17) (l:Word) (r:Cells):Cfg 16:=
 ⟨q,Tape.mk₂ (l.map some) r⟩
private def pull(last:Bool):Fin 17:=if last then 3 else 2
private def finish(last:Bool):Fin 17:=if last then 16 else 0
private def machine:Machine 16:=fun q a=>
 match q.val with
 | 0=>some (if a.isSome then 0 else 1,.move .right)
 | 1=>some (pull a.isSome,.move .left)
 | 2=>some (4,.move .left)
 | 3=>some (5,.move .left)
 | 4=>some (match a with | none=>12 | some b=>if b then 7 else 6,.move .right)
 | 5=>some (match a with | none=>13 | some b=>if b then 9 else 8,.move .right)
 | 6=>some (10,.write (some false))
 | 7=>some (10,.write (some true))
 | 8=>some (11,.write (some false))
 | 9=>some (11,.write (some true))
 | 10=>some (2,.move .left)
 | 11=>some (3,.move .left)
 | 12=>some (14,.write none)
 | 13=>some (15,.write none)
 | 14=>some (0,.move .right)
 | 15=>some (16,.move .right)
 | _=>none
private theorem scan(v l:Word)(r:Cells):
  run machine (R 0 l (v.map some++r)) (R 0 (v.reverse++l) r) v.length:=by
 induction v generalizing l with
 | nil=>rfl
 | cons a v ih=>
  have h:run machine (R 0 l (some a::(v.map some++r)))
    (R 0 (a::l) (v.map some++r)) 1:=rfl
  simpa only[map_cons,cons_append,length_cons,reverse_cons,
   append_assoc,nil_append,Nat.one_add,Nat.succ_eq_add_one] using chain h (ih (a::l))
private theorem shift(last:Bool)(l:Word)(b:Option Bool)(r:Cells):
  run machine (R (pull last) l (b::r))
   (R (finish last) [] (l.reverse.map some++r)) (4*l.length+4):=by
 induction l generalizing b r with
 | nil=>
  have he:ListBlank.mk [none]=ListBlank.mk ([]:Cells):=
   ListBlank.cons_head_tail (ListBlank.mk [])
  have h:run machine (R (pull last) [] (b::r))
    (R (if last then 13 else 12) [] (b::r)) 2:=by
   cases last
   ·change some (⟨12,((Tape.mk₂ [] (b::r)).move .left).move .right⟩:Cfg 16)=_
    rw[Tape.move_left_right]
    rfl
   ·change some (⟨13,((Tape.mk₂ [] (b::r)).move .left).move .right⟩:Cfg 16)=_
    rw[Tape.move_left_right]
    rfl
  have h':run machine (R (if last then 13 else 12) [] (b::r))
    (R (finish last) [] r) 2:=by
   cases last
   ·change some (⟨0,Tape.mk' (ListBlank.mk [none]) (ListBlank.mk r)⟩:Cfg 16)=_
    rw[he]
    rfl
   ·change some (⟨16,Tape.mk' (ListBlank.mk [none]) (ListBlank.mk r)⟩:Cfg 16)=_
    rw[he]
    rfl
  exact chain (i:=2) (j:=2) h h'
 | cons a l ih=>
  have h:run machine (R (pull last) (a::l) (b::r))
    (R (pull last) l (some a::some a::r)) 4:=by
   cases last <;> cases a <;> rfl
  rw[reverse_cons,map_append,append_assoc,length_cons,
   show 4*(l.length+1)+4=4+(4*l.length+4) by omega]
  exact chain h (ih (some a) (some a::r))
private theorem once(v:Word)(b:Option Bool)(r:Cells):
  run machine (R 0 [] (v.map some++none::b::r))
   (R (finish b.isSome) [] (v.map some++b::r)) (5*v.length+6):=by
 have h:=scan v [] (none::b::r)
 rw[append_nil] at h
 have look:run machine (R 0 v.reverse (none::b::r))
   (R (pull b.isSome) v.reverse (none::b::r)) 2:=by
  cases b <;> rfl
 have g:=shift b.isSome v.reverse none (b::r)
 rw[reverse_reverse,length_reverse] at g
 rw[show 5*v.length+6=v.length+2+(4*v.length+4) by omega]
 exact chain (chain h look) g
private theorem exact_run(v:Word)(a:Bool)(w:Word)(d:ℕ):
  run machine (R 0 [] (gap v (d+1) (a::w)))
   (R 16 [] ((v++a::w).map some)) ((d+1)*(5*v.length+6)):=by
 induction d with
 | zero=>
  rw[map_append,Nat.zero_add,one_mul,gap,append_assoc]
  exact once v (some a) (w.map some)
 | succ d ih=>
  have h:=once v none (List.replicate d none++(a::w).map some)
  simp only[gap,append_assoc,List.replicate_succ,cons_append] at ih ⊢
  rw[Nat.succ_mul,Nat.add_comm]
  exact chain h ih
private theorem tight(v w:Word)(d:ℕ)(hw:w≠[])(hd:1≤d):
  Run machine (gap v d w) ((v++w).map some) (d*(5*v.length+6)):=by
 cases w with
 | nil=>contradiction
 | cons a w=>
  cases d with
  | zero=>omega
  | succ d=>exact ⟨_,_,le_rfl,exact_run v a w d,rfl,rfl⟩
end Gap.Close
namespace Gap.Skip
open BindTM
private def pairs(x:Word):=x.flatMap (fun b=>[true,b])
private def pack(x:Word):=x.flatMap (fun b=>[true,b])++[false]
private theorem pairs_length(x:Word):(pairs x).length=2*x.length:=by
 induction x with
 | nil=>rfl
 | cons b x ih=>
  rw[show pairs (b::x)=true::b::pairs x from rfl]
  simp only[length_cons,ih]
  omega
private theorem length(x:Word):(pack x).length=2*x.length+1:=by
 change (pairs x++[false]).length=_
 rw[length_append,pairs_length]
 rfl
private abbrev Raw:=List (Option Bool)
private abbrev ones(n:ℕ):Raw:=List.replicate n (some true)
private abbrev blanks(n:ℕ):Raw:=List.replicate n none
variable {s:ℕ}
private def R(q:Fin (s+1)) (l r:Raw):Cfg s:=⟨q,Tape.mk₂ l r⟩
private def L(q:Fin (s+1)) (l r:Raw):Cfg s:=
 ⟨q,(Tape.mk₂ l r).move .left⟩
private def Steps(M:Machine s) (x y:Cfg s) (k:ℕ):Prop:=
 (tick M)^[k] (some x)=some y
private theorem chain{M:Machine s}{x y z:Cfg s}{a b:ℕ}
  (f:Steps M x y a) (g:Steps M y z b):Steps M x z (a+b):=by
 unfold Steps at*
 rw[Nat.add_comm,Function.iterate_add_apply,f,g]
private theorem left_cons(q:Fin (s+1))(a:Option Bool)(l r:Raw):
  L q (a::l) r=R q l (a::r):=by
 have h:(Tape.mk₂ l (a::r)).move .right=Tape.mk₂ (a::l) r:=rfl
 unfold L R
 rw[←h,Tape.move_right_left]
private theorem go_left(M:Machine s)(q j:Fin (s+1))(a:Option Bool)
  (l r:Raw) (h:M q a=some (j,.move .left)):
  Steps M (L q (a::l) r) (L j l (a::r)) 1:=by
 rw[left_cons]
 change (M q a).map _=_
 rw[h]
 rfl
private theorem rewind(M:Machine s)(q e:Fin (s+1))
  (hm:∀b:Bool,M q (some b)=some (q,.move .left))
  (ht:M q none=some (e,.move .right)) (l:Word) (r:Raw):
  Steps M (L q (l.map some) r) (R e [] (l.reverse.map some++r)) (l.length+1):=by
 induction l generalizing r with
 | nil=>
  change (M q none).map _=_
  rw[ht]
  change some (⟨e,((Tape.mk₂ [] r).move .left).move .right⟩:Cfg s)=_
  rw[Tape.move_left_right]
  rfl
 | cons b l ih=>
  simpa only[reverse_cons,map_append,map_cons,map_nil,
   append_assoc,singleton_append,length_cons,Nat.one_add] using
   chain (go_left M q q (some b) (l.map some) r (hm b)) (ih (some b::r))
private def machine:Machine 6:=fun q a=>
 match q.val with
 | 0=>if a=some true then some (6,.move .right) else some (1,.move .right)
 | 1=>if a=some true then some (2,.write none) else some (3,.write none)
 | 2=>some (1,.move .right)
 | 3=>if a.isSome then some (4,.move .left) else some (3,.move .left)
 | 4=>if a.isSome then some (4,.move .left) else some (5,.move .right)
 | 6=>some (0,.move .right)
 | _=>none
private theorem scanPairs(x:Word)(l r:Raw):
  Steps machine (R 0 l ((pairs x).map some++r))
   (R 0 ((pairs x).reverse.map some++l) r) (2*x.length):=by
 induction x generalizing l with
 | nil=>rfl
 | cons b x ih=>
  have step:Steps machine (R 0 l ((pairs (b::x)).map some++r))
    (R 0 (some b::some true::l) ((pairs x).map some++r)) 2:=rfl
  rw[length_cons,show 2*(x.length+1)=2+2*x.length by omega]
  simpa only[show pairs (b::x)=true::b::pairs x from rfl,
   reverse_cons,map_append,map_cons,map_nil,
   append_assoc,cons_append,nil_append] using
   chain step (ih (some b::some true::l))
private theorem erase(m:ℕ)(l r:Raw):
  Steps machine (R 1 l (ones m++some false::r))
   (R 3 (blanks m++l) (none::r)) (2*m+1):=by
 induction m generalizing l with
 | zero=>rfl
 | succ m ih=>
  have step:Steps machine (R 1 l (ones (m+1)++some false::r))
    (R 1 (none::l) (ones m++some false::r)) 2:=by
   rw[show ones (m+1)=some true::ones m from List.replicate_succ]
   rfl
  rw[show blanks (m+1)=blanks m++[none] from List.replicate_succ',
   append_assoc,singleton_append,show 2*(m+1)+1=2+(2*m+1) by omega]
  exact chain step (ih (none::l))
private theorem cross(m:ℕ)(l r:Raw):
  Steps machine (L 3 (blanks m++l) r) (L 3 l (blanks m++r)) m:=by
 induction m generalizing r with
 | zero=>rfl
 | succ m ih=>
  have step:Steps machine (L 3 (blanks (m+1)++l) r)
    (L 3 (blanks m++l) (none::r)) 1:=by
   rw[show blanks (m+1)=none::blanks m from List.replicate_succ]
   exact go_left machine 3 3 none _ _ rfl
  have e:blanks (m+1)++r=blanks m++none::r:=by
   rw[show blanks (m+1)=blanks m++[none] from List.replicate_succ',
    append_assoc,singleton_append]
  rw[e,Nat.add_comm m 1]
  simpa only[Nat.add_comm] using chain step (ih (none::r))
private theorem prep(x:Word)(m:ℕ)(w:Word):
  Run machine ((pack x++field m++w).map some) (gap (pack x) (m+1) w)
   (20*(x.length+m+1)):=by
 let r:=w.map some
 let u:=some false::(pairs x).reverse.map some
 let v:=ones m++some false::r
 have a:=scanPairs x [] (some false::v)
 rw[append_nil] at a
 have b:Steps machine (R 0 ((pairs x).reverse.map some) (some false::v))
   (R 1 u v) 1:=rfl
 have c:=erase m u r
 have d:Steps machine (R 3 (blanks m++u) (none::r))
   (L 3 (blanks m++u) (none::r)) 1:=rfl
 have e:=cross m u (none::r)
 have f:=go_left machine 3 4 (some false) ((pairs x).reverse.map some)
  (blanks m++none::r) rfl
 have g:=rewind machine 4 5 (fun _=>rfl) rfl (pairs x).reverse
  (some false::(blanks m++none::r))
 rw[length_reverse,pairs_length,reverse_reverse] at g
 have h:=chain (chain (chain (chain (chain (chain a b) c) d) e) f) g
 have input:((pack x++field m++w).map some)=
   (pairs x).map some++some false::v:=by
  simp[pack,pairs,field,ones,v,r,List.map_replicate,append_assoc]
 have output:gap (pack x) (m+1) w=
   (pairs x).map some++some false::(blanks m++none::r):=by
  simp only[gap,pack,pairs,map_append,map_cons,map_nil,
   append_assoc,cons_append,nil_append,blanks,r,List.replicate_succ']
 rw[input,output]
 refine ⟨_,_,?_,h,rfl,rfl⟩
 omega
private theorem scan(M:Machine s)(q:Fin (s+1))(xs l r:Raw)
  (h:∀a∈xs,M q a=some (q,.move .right)):
  Steps M (R q l (xs++r)) (R q (xs.reverse++l) r) xs.length:=by
 induction xs generalizing l with
 | nil=>rfl
 | cons a xs ih=>
  have step:Steps M (R q l (a::(xs++r))) (R q (a::l) (xs++r)) 1:=by
   change (M q a).map _=_
   rw[h a List.mem_cons_self]
   rfl
  simpa only[cons_append,reverse_cons,append_assoc,
   nil_append,length_cons,Nat.one_add] using
   chain step (ih (a::l) (fun b hb=>h b (List.mem_cons_of_mem _ hb)))
private def stripMachine:Machine 4:=fun q a=>
 match q.val with
 | 0=>if a.isSome then some (0,.move .right) else some (1,.move .left)
 | 1=>some (2,.write none)
 | 2=>some (3,.move .left)
 | 3=>if a.isSome then some (3,.move .left) else some (4,.move .right)
 | _=>none
private theorem strip(x:Word):
  BindTM.Clean stripMachine (x++[false]) x (20*(x.length+1)):=by
 have a:=scan stripMachine 0 (x.map some) [] [some false] (by
  intro b hb
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hb
  rfl)
 simp only[append_nil,List.length_map,←List.map_reverse] at a
 let l:=x.reverse.map some
 have b:Steps stripMachine (R 0 l [some false]) (R 0 (some false::l) []) 1:=rfl
 have c:Steps stripMachine (R 0 (some false::l) []) (L 1 (some false::l) []) 1:=rfl
 have d:Steps stripMachine (L 1 (some false::l) []) (L 3 l []) 2:=by
  rw[left_cons]
  rfl
 have e:=rewind stripMachine 3 4 (fun _=>rfl) rfl x.reverse []
 simp only[reverse_reverse,length_reverse,append_nil] at e
 have h:=chain (chain (chain (chain a b) c) d) e
 unfold BindTM.Clean
 rw[map_append]
 refine ⟨_,_,?_,h,rfl,rfl⟩
 omega
private theorem strip_clean{ι:Type}(x:ι→Word):
  BindTM.PC (fun i=>x i++[false]) x:=by
 refine ⟨4,stripMachine,20,1,fun i=>?_⟩
 obtain ⟨k,z,hk,run,halt,tape⟩:=strip (x i)
 refine ⟨k,z,?_,run,halt,tape⟩
 simp only[pow_one,length_append,length_cons,length_nil]
 omega
end Gap.Skip
namespace Gap
open BindTM
private theorem combine{s r:ℕ}{M:Machine s}{N:Machine r}{x y z:List (Option Bool)}
  {i j t:ℕ} (h:Run M x y i) (g:Run N y z j) (ht:j+(i+1)≤t):
  Run (join M N) x z t:=by
 obtain ⟨k,u,hk,he,hh,hy⟩:=h
 obtain ⟨l,v,hl,hr,hn,hz⟩:=g
 have h1:=sim M (join M N) (inl r) (left_sim M N) _ _ _ he
 have h2:tick (join M N) (some (liftC (inl r) u))=
   some (liftC (inr s) (TM0.init y:Cfg r)):=by
  have hu:M u.q u.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hh
  have hw:join M N (inl r u.q) u.Tape.head=
    some (inr s (0:Fin (r+1)),.write u.Tape.head):=by
   simp[join,inl,u.q.isLt,hu]
  change (join M N (inl r u.q) u.Tape.head).map _=_
  rw[hw]
  change some (⟨inr s (0:Fin (r+1)),u.Tape.write u.Tape.head⟩:Cfg (s+r+1))=_
  rw[Tape.write_self,hy]
  rfl
 have h3:=sim N (join M N) (inr s) (by
  intro q c a d hstep
  rw[right_step,hstep]
  rfl) (TM0.init y) v l hr
 have htime:l+(k+1)≤t:=by omega
 refine ⟨l+(k+1),liftC (inr s) v,htime,?_,?_,hz⟩
 ·change (tick (join M N))^[l+(k+1)] (some (liftC (inl r) (TM0.init x:Cfg s)))=_
  rw[Function.iterate_add_apply,Function.iterate_succ_apply' _ k,h1,h2,h3]
 ·have hnv:N v.q v.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hn
  change (join M N (inr s v.q) v.Tape.head).map _=none
  rw[right_step,hnv]
  rfl
private theorem surround{s:ℕ}{M:Machine s}(x v w:Word)(t:ℕ)
  (h:Clean M (Skip.pack x) v t) (hw:w≠[]):
  Clean (join (join Skip.machine M) Close.machine)
   (Skip.pack x++field (2*t)++w) (v++w)
   (50*((Skip.pack x++field (2*t)++w).length+1)^2):=by
 obtain ⟨d,hd,bd,step⟩:=splice M _ _ w t (2*t+1) h le_rfl
 have prep:=combine (Skip.prep x (2*t) w) step le_rfl
 apply combine prep (Close.tight v w d hw hd)
 let D:=(Skip.pack x++field (2*t)++w).length+1
 have len:D=2*x.length+1+(2*t+1)+w.length+1:=by
  simp only[D,length_append,Skip.length,Lang.markLen]
 have hv:=CB.output_bound M _ _ _ (forget h)
 rw[Skip.length] at hv bd
 have prod:=Nat.mul_le_mul (show d≤2*D by omega) (show 5*v.length+6≤8*D by omega)
 rw[show 2*D*(8*D)=16*D^2 by ring] at prod
 have hD:D≤D^2:=by rw[pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
 change _≤50*D^2
 omega
variable {ι:Type}
private theorem framed{x y:ι→Word}(h:PC x y)(w:ι→Word)(hw:∀i,w i≠[]):
  ∃a p:ℕ,PC (fun i=>Skip.pack (x i)++
   field (2*(a*((Skip.pack (x i)).length+1)^p))++w i) (fun i=>y i++w i):=by
 have read:PC (fun i=>Skip.pack (x i)) x:=
  seqC (Skip.strip_clean (fun i=>PairCodec.pack (x i))) (PairCodec.decode_family x)
 obtain ⟨s,M,a,p,H⟩:=seqC read h
 exact ⟨a,p,_,_,50,2,fun i=>surround _ _ _ _ (H i) (hw i)⟩
end Gap
namespace Gap
open BindTM LoopTM Lang
variable {ι:Type}
private theorem rotate(m:ι→ℕ)(w:ι→Word):
  PC (fun j=>field (m j)++w j) (fun j=>w j++field (m j)):=by
 let x:=fun j t=>w j++List.replicate t true
 have h:PC (fun j=>field (m j)++w j) (fun j=>x j (m j)):=by
  have init:∀j,x j 0=w j:=by intro j; simp[x]
  suffices h:PC (fun j=>field (m j)++x j 0) (fun j=>x j (m j)) by
   simpa only[init] using h
  apply countDn m x
  ·refine ⟨1,1,fun j t ht=>?_⟩
   simp only[x,length_append,length_replicate,one_mul,pow_one]
   omega
  ·simpa only[x,nil_append,List.replicate_succ',append_assoc] using
    CG.clean_wrap
     (fun e:Edge m=>field (m e.val.1-e.val.2)++x e.val.1 e.val.2) [] [true]
 simpa only[x,field,nil_append,append_assoc] using
  seqC h (CG.clean_wrap (fun j=>x j (m j)) [] [false])
private theorem layout(x w:ι→Word)(a p:ℕ):
  PC (fun i=>field (x i).length++(x i++w i))
   (fun i=>Skip.pack (x i)++field (2*(a*((Skip.pack (x i)).length+1)^p))++w i):=by
 let u (i:ι):=field (x i).length++(x i++w i)
 let m (i:ι):=2*(a*((Skip.pack (x i)).length+1)^p)
 let l (i:ι):=[m i,(w i).length]
 let clock (v:Env):=2*(a*(2*read 1 v+1+1)^p)
 let extra (v:Env):=read 0 v-read 1 v-(read 1 v+1)
 have hc:Num clock:=
  (Num.const 2).mul ((Num.const a).mul
   (((((Num.const 2).mul (.var 1)).add (.const 1)).add (.const 1)).pow p))
 have he:Num extra:=
  ((Num.var 0).sub (.var 1)).sub ((Num.var 1).add (.const 1))
 have setup:PC u (fun i=>field (x i).length++((l i).flatMap field++(x i++w i))):=by
  refine seqC (Head.mark u) ?_
  have h:=regs 2 (fun i=>[(u i).length,(x i).length]) (fun _=>rfl)
   (fun i=>x i++w i) [read 1,clock,extra] (by
    intro g hg
    simp only[List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    ·exact .var 1
    ·exact hc
    ·exact he)
  have ec (i:ι):clock [(u i).length,(x i).length]=m i:=by
   rw[show m i=2*(a*((Skip.pack (x i)).length+1)^p) by rfl,Skip.length]
   rfl
  have ew (i:ι):extra [(u i).length,(x i).length]=(w i).length:=by
   change (u i).length-(x i).length-((x i).length+1)=_
   simp only[u,length_append,markLen]
   omega
  have er (i:ι):read 1 [(u i).length,(x i).length]=(x i).length:=rfl
  simp only[map_cons,map_nil,ec,ew,er] at h
  simpa only[l,enc,flatMap_cons,flatMap_nil,append_nil,append_assoc,u] using h
 have move:=walk 2 l (fun _=>rfl) x w (fun b=>[true,b])
 have finish:=CG.clean_wrap
  (fun i=>(l i).flatMap field++(w i++(x i).flatMap (fun b=>[true,b]))) [] [false]
 have mid:PC u
   (fun i=>field (m i)++(field (w i).length++(w i++Skip.pack (x i)))):=by
  simpa only[l,Skip.pack,nil_append,flatMap_cons,flatMap_nil,
   append_nil,append_assoc] using seqC setup (seqC move finish)
 have turn:=rotate m (fun i=>field (w i).length++(w i++Skip.pack (x i)))
 have last:=walk 0 (fun _=>[]) (fun _=>rfl) w
  (fun i=>Skip.pack (x i)++field (m i)) (fun b=>[b])
 simp only[append_assoc] at turn
 simpa only[u,m,flatMap_nil,nil_append,append_assoc,List.flatMap_singleton']
  using seqC (seqC mid turn) last
end Gap
namespace Gap
open BindTM Lang
variable {ι:Type}
private theorem right{x y:ι→Word}(h:PC x y)(w:ι→Word):
  PC (fun i=>field (x i).length++(x i++w i)) (fun i=>y i++w i):=by
 obtain ⟨a,p,run⟩:=framed h (fun i=>w i++[false]) (by simp)
 have first:=CG.clean_wrap (fun i=>field (x i).length++(x i++w i)) [] [false]
 have put:=layout x (fun i=>w i++[false]) a p
 have last:=Skip.strip_clean (fun i=>y i++w i)
 simp only[nil_append,append_assoc] at first last
 exact seqC first (seqC put (seqC run last))
private theorem swap(u v:ι→Word):
  PC (fun i=>field (u i).length++(u i++v i))
   (fun i=>field (v i).length++(v i++u i)):=by
 let n:=fun i=>(u i).length
 let z:=fun i=>field (n i)++(u i++v i)
 let r:=fun i=>[(z i).length,n i]
 have g:=regs 2 r (fun _=>rfl) (fun i=>u i++v i)
  [read 1,fun a=>read 0 a-(2*read 1 a+1)] (by
   simp only[List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
   exact ⟨.var 1,.sub (.var 0) (.add (.mul (.const 2) (.var 1)) (.const 1))⟩)
 have h (i:ι):(z i).length-(2*n i+1)=(v i).length:=by
  simp only[z,n,length_append,markLen]
  omega
 change PC (fun i=>enc [(z i).length,n i] (u i++v i))
  (fun i=>enc [n i,(z i).length-(2*n i+1)] (u i++v i)) at g
 have go:=walk 1 (fun i=>[(v i).length]) (fun _=>rfl) u v (fun b=>[b])
 simp only[h,enc,flatMap_cons,flatMap_nil,append_nil,append_assoc] at g go
 have one (w:Word):w.flatMap (fun b=>[b])=w:=by
  induction w <;> simp_all only [flatMap_nil,flatMap_cons,singleton_append]
 simp only[one] at go
 exact seqC (Head.mark z) (seqC g go)
private theorem mapped(x:ι→Word)(f:Bool→Bool):
  PC x (fun i=>(x i).map f):=by
 have hh (w:Word):w.flatMap (fun b=>[f b])=w.map f:=by
  induction w <;> simp_all only [flatMap_nil,flatMap_cons,singleton_append,
   map_cons,map_nil]
 have hw:=walk 0 (fun _=>[]) (fun _=>rfl) x (fun _=>[]) (fun b=>[f b])
 simp only[hh,flatMap_nil,nil_append,append_nil] at hw
 exact seqC (Head.mark x) hw
private theorem pair(x y z:ι→Word)(f:Bool→Bool)
  (hy:PolyTransduces x y) (hz:PolyTransduces (fun i=>(x i).map f) z):
  PolyTransduces x (fun i=>field (y i).length++y i++z i):=by
 have zclean:=seqC (mapped x f) (PairSim.clean hz)
 have one:=right (seqC zclean (Head.mark z)) x
 have two:=right (seqC (PairSim.clean hy) (Head.mark y)) z
 have copy:=Dup.dup x
 simp only[append_assoc] at one copy
 obtain ⟨s,M,c,k,run⟩:=seqC copy (seqC one (seqC (swap z x) two))
 exact ⟨s,M,c,k,fun i=>forget (run i)⟩
end Gap


private theorem pair_thm :
    ∀ (x1 : Type) (x2 x3 x4 : x1 → PEqualBQP.UniformLanguages.Word) (x5 : Bool → Bool), PEqualBQP.UniformLanguages.PolyTransduces x2 x3 → PEqualBQP.UniformLanguages.PolyTransduces (fun (x7 : x1) => List.map x5 (x2 x7)) x4 → PEqualBQP.UniformLanguages.PolyTransduces x2 fun (x8 : x1) => PEqualBQP.UniformLanguages.field (List.length (x3 x8)) ++ x3 x8 ++ x4 x8 := by
  intro ι x y z f h g
  exact Gap.pair x y z f h g
end PairMod

namespace EvalMod
namespace CounterLang

open PEqualBQP.UniformLanguages

private abbrev Env := List ℕ

private def read (i : ℕ) (v : Env) : ℕ := v[i]?.getD 0

private inductive Num : (Env → ℕ) → Prop
  | const (a : ℕ) : Num (fun _ => a)
  | var (i : ℕ) : Num (read i)
  | add {f g} : Num f → Num g → Num (fun v => f v + g v)
  | sub {f g} : Num f → Num g → Num (fun v => f v - g v)
  | mul {f g} : Num f → Num g → Num (fun v => f v * g v)
  | cond {a b f g} : Num a → Num b → Num f → Num g →
      Num (fun v => if a v < b v then f v else g v)

private inductive Print : (Env → Word) → Prop
  | fieldOf {f} : Num f → Print (fun v => field (f v))
  | nil : Print (fun _ => [])
  | append {f g} : Print f → Print g → Print (fun v => f v ++ g v)
end CounterLang

namespace CounterLang
open PEqualBQP.UniformLanguages

private theorem Num.pow {f} (hf : Num f) (k : ℕ) : Num (fun v => f v ^ k) := by
  induction k with
  | zero => simpa using (Num.const 1)
  | succ k ih => simp only [pow_succ]; exact ih.mul hf

private theorem Num.iteEq {a b f g} (ha : Num a) (hb : Num b) (hf : Num f) (hg : Num g) :
    Num (fun v => if a v = b v then f v else g v) := by
  convert Num.cond ha hb hg (Num.cond hb ha hg hf) using 1
  funext v
  split_ifs <;> first | rfl | omega

private theorem read_tail (i : ℕ) (v : Env) : read i v.tail = read (i+1) v := by
  cases v <;> rfl

private theorem Num.comp {f} (hf : Num f) (p : Env → Env)
    (hp : ∀ i, Num (fun v => read i (p v))) : Num (fun v => f (p v)) := by
  induction hf with
  | const a => exact Num.const a
  | var i => exact hp i
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j
  | sub _ _ i j => exact i.sub j
  | cond _ _ _ _ i j k l => exact Num.cond i j k l

private theorem Num.lift {f} (hf : Num f) : Num (fun v => f v.tail) := by
  apply hf.comp List.tail
  intro i
  simp only [read_tail]
  exact Num.var _
end CounterLang
namespace CleanBounds

open PEqualBQP.UniformLanguages Turing

private abbrev Cfg (s : ℕ) := TM0.Cfg (Option Bool) (Fin (s + 1))
private abbrev tick {s : ℕ} (M : Machine s) (v : Option (Cfg s)) := v.bind (TM0.step M)

private def clearFrom (T : Tape (Option Bool)) (n : ℕ) : Prop :=
  ∀ i : ℕ, n ≤ i → T.nth (i : ℤ) = none

private theorem advance {s : ℕ} (M : Machine s) (u v : Cfg s) (n : ℕ)
    (h : TM0.step M u = some v) (hc : clearFrom u.Tape n) :
    clearFrom v.Tape (n + 1) := by
  simp only [TM0.step, Option.map_eq_some_iff] at h
  rcases h with ⟨⟨r, act⟩, hm, rfl⟩
  intro i hi
  cases act with
  | write a =>
    change (u.Tape.write a).nth (i : ℤ) = none
    rw [Tape.write_nth, ite_eq_right (by omega)]
    exact hc i (by omega)
  | move d =>
    change (u.Tape.move d).nth (i : ℤ) = none
    cases d with
    | left =>
      rw [Tape.move_left_nth, show (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) by omega]
      exact hc _ (by omega)
    | right =>
      rw [Tape.move_right_nth, show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by omega]
      exact hc _ (by omega)

private theorem blank_region {s : ℕ} (M : Machine s) (w : Word) (k : ℕ) (z : Cfg s)
    (h : (tick M)^[k] (some (TM0.init (w.map some))) = some z) :
    clearFrom z.Tape (w.length + k) := by
  induction k generalizing z with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst z
    intro i hi
    change (Tape.mk' (ListBlank.mk []) (ListBlank.mk (w.map some))).nth (i : ℤ) = none
    rw [Tape.mk'_nth_nat, ListBlank.nth_mk]
    exact List.getI_eq_default _ (by simpa using hi)
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h
    cases ht : (tick M)^[k] (some (TM0.init (w.map some))) with
    | none =>
      rw [ht] at h
      change (none : Option (Cfg s)) = some z at h
      cases h
    | some u =>
      rw [ht] at h
      exact advance M u z (w.length + k) h (ih u ht)

private theorem output_bound {s : ℕ} (M : Machine s) (w v : Word) (t : ℕ)
    (h : OutputsWithin M w v t) : v.length ≤ w.length + t := by
  rcases h with ⟨z, ⟨⟨⟨k, he⟩, hle⟩⟩, _, hr⟩
  change k ≤ t at hle
  by_contra! hgt
  have hm : w.length + t < (v.map some).length := by simpa using hgt
  have hb := blank_region M w k z he (w.length + t) (by omega)
  rw [← Tape.right₀_nth, hr, ListBlank.nth_mk, List.getI_eq_getElem _ hm,
      List.getElem_map] at hb
  cases hb

private theorem bump (n c k : ℕ) : n + c * (n + 1)^k + 1 ≤ (c + 1) * (n + 1)^(k+1) := by
  have hp : 1 ≤ (n + 1)^k := Nat.one_le_pow _ _ (by omega)
  have h1 : (n + 1)^k ≤ (n + 1)^(k + 1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h2 : n + 1 ≤ (n + 1)^(k + 1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ hp
  have h3 := Nat.mul_le_mul_left c h1
  rw [Nat.add_mul, one_mul]
  omega

end CleanBounds

namespace CleanBind

open PEqualBQP.UniformLanguages Turing

private abbrev Cfg (s : ℕ) := TM0.Cfg (Option Bool) (Fin (s+1))
private abbrev tick {s : ℕ} (M : Machine s) (v : Option (Cfg s)) := v.bind (TM0.step M)
private def inl {s : ℕ} (r : ℕ) (q : Fin (s+1)) : Fin (s+r+1+1) := ⟨q.val,by omega⟩
private def inr (s : ℕ) {r : ℕ} (q : Fin (r+1)) : Fin (s+r+1+1) := ⟨s+1+q.val,by omega⟩
private def liftCfg {a b : ℕ} (f : Fin (a+1) → Fin (b+1)) (z : Cfg a) : Cfg b := ⟨f z.q,z.Tape⟩

private def join {s r : ℕ} (M : Machine s) (N : Machine r) : Machine (s+r+1) := fun q a =>
  if h : q.val < s+1 then
    match M ⟨q.val,h⟩ a with
    | some (j,u) => some (inl r j,u)
    | none => some (inr s (0 : Fin (r+1)), .write a)
  else (N ⟨q.val - (s+1),by omega⟩ a).map (fun ju => (inr s ju.1,ju.2))

private theorem sim {a b : ℕ} (M : Machine a) (P : Machine b) (f : Fin (a+1) → Fin (b+1))
    (h : ∀ q c j u, M q c = some (j,u) → P (f q) c = some (f j,u))
    (x y : Cfg a) (k : ℕ) (he : (tick M)^[k] (some x) = some y) :
    (tick P)^[k] (some (liftCfg f x)) = some (liftCfg f y) := by
  induction k generalizing y with
  | zero =>
    simp only [Function.iterate_zero_apply,Option.some.injEq] at he ⊢
    rw [he]
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at he ⊢
    cases hw : (tick M)^[k] (some x) with
    | none => rw [hw] at he; change (none : Option (Cfg a)) = some y at he; cases he
    | some z =>
      rw [hw] at he
      rw [ih z hw]
      change TM0.step M z = some y at he
      simp only [TM0.step,Option.map_eq_some_iff] at he
      rcases he with ⟨⟨j,u⟩,hh,rfl⟩
      change (P (f z.q) z.Tape.head).map _ = _
      rw [h _ _ _ _ hh]
      cases u <;> rfl

private theorem left_sim {s r : ℕ} (M : Machine s) (N : Machine r) (q c j u)
    (h : M q c = some (j,u)) : join M N (inl r q) c = some (inl r j,u) := by
  simp [join,inl,q.isLt,h]

private theorem right_step {s r : ℕ} (M : Machine s) (N : Machine r) (q : Fin (r+1)) (c) :
    join M N (inr s q) c = (N q c).map (fun ju => (inr s ju.1,ju.2)) := by
  have ha : ¬ (inr s q).val < s+1 := by simp only [inr]; omega
  simp only [join,dite_eq_right ha]
  have hq : (⟨(inr s q).val - (s+1),by simp only [inr]; omega⟩ : Fin (r+1)) = q := by
    apply Fin.ext
    simp only [inr]
    omega
  rw [hq]

private def Clean {s : ℕ} (M : Machine s) (x y : Word) (t : ℕ) : Prop :=
  ∃ (k : ℕ) (z : Cfg s), k ≤ t ∧ (tick M)^[k] (some (TM0.init (x.map some))) = some z ∧
    TM0.step M z = none ∧ z.Tape = Tape.mk₁ (y.map some)

private theorem transport {s r : ℕ} (M : Machine s) (N : Machine r) (x y : Word) (i j t l : ℕ)
    (h : Clean M x y i) (v : Cfg r) (hl : l ≤ j)
    (hr : (tick N)^[l] (some (TM0.init (y.map some))) = some v)
    (hn : TM0.step N v = none) (ht : j+(i+1) ≤ t) :
    ∃ k, k ≤ t ∧ (tick (join M N))^[k] (some (TM0.init (x.map some))) =
      some (liftCfg (inr s) v) ∧ TM0.step (join M N) (liftCfg (inr s) v) = none := by
  obtain ⟨k,u,hk,he,hh,hy⟩ := h
  have h1 := sim M (join M N) (inl r) (left_sim M N) _ _ _ he
  have h2 : tick (join M N) (some (liftCfg (inl r) u)) =
      some (liftCfg (inr s) (TM0.init (y.map some) : Cfg r)) := by
    have hu : M u.q u.Tape.head = none := by
      simpa only [TM0.step,Option.map_eq_none_iff] using hh
    have hw : join M N (inl r u.q) u.Tape.head =
        some (inr s (0:Fin (r+1)),.write u.Tape.head) := by
      simp [join,inl,u.q.isLt,hu]
    change (join M N (inl r u.q) u.Tape.head).map _ = _
    rw [hw]
    change some (⟨inr s (0:Fin (r+1)),u.Tape.write u.Tape.head⟩ : Cfg (s+r+1)) = _
    rw [Tape.write_self,hy]
    rfl
  have h3 := sim N (join M N) (inr s) (by
    intro q c a d hstep
    rw [right_step, hstep]
    rfl) (TM0.init (y.map some)) v l hr
  have htime : l+(k+1) ≤ t := by omega
  refine ⟨l+(k+1),htime,?_,?_⟩
  · change (tick (join M N))^[l+(k+1)] (some (liftCfg (inl r) (TM0.init (x.map some) : Cfg s))) = _
    rw [Function.iterate_add_apply,Function.iterate_succ_apply' _ k,h1,h2,h3]
  · have hnv : N v.q v.Tape.head = none := by
      simpa only [TM0.step,Option.map_eq_none_iff] using hn
    change (join M N (inr s v.q) v.Tape.head).map _ = none
    rw [right_step,hnv]
    rfl

private theorem bind {s r : ℕ} (M : Machine s) (N : Machine r) (x y z : Word) (i j t : ℕ)
    (h : Clean M x y i) (g : OutputsWithin N y z j) (ht : j+(i+1) ≤ t) :
    OutputsWithin (join M N) x z t := by
  obtain ⟨v,⟨⟨⟨l,hr⟩,hl⟩⟩,hn,hz⟩ := g
  change l ≤ j at hl
  obtain ⟨k,hk,he,hh⟩ := transport M N x y i j t l h v hl hr hn ht
  exact ⟨liftCfg (inr s) v,⟨⟨⟨k,he⟩,hk⟩⟩,hh,hz⟩

private theorem bind_clean {s r : ℕ} (M : Machine s) (N : Machine r) (x y z : Word) (i j t : ℕ)
    (h : Clean M x y i) (g : Clean N y z j) (ht : j+(i+1) ≤ t) :
    Clean (join M N) x z t := by
  obtain ⟨l,v,hl,hr,hn,hz⟩ := g
  obtain ⟨k,hk,he,hh⟩ := transport M N x y i j t l h v hl hr hn ht
  exact ⟨k,liftCfg (inr s) v,hk,he,hh,hz⟩

private def PolyClean {ι : Type} (x y : ι → Word) : Prop :=
  ∃ (s : ℕ) (M : Machine s) (a p : ℕ), ∀ i, Clean M (x i) (y i) (a*((x i).length + 1)^p)

private theorem forget {s : ℕ} {M : Machine s} {x y : Word} {t : ℕ} (h : Clean M x y t) :
    OutputsWithin M x y t := by
  obtain ⟨k,u,hk,he,hh,hy⟩ := h
  refine ⟨u,⟨⟨⟨k,he⟩,hk⟩⟩,hh,?_⟩
  rw [hy]
  exact Tape.mk'_right₀ _ _

private theorem clock {s : ℕ} {M : Machine s} {x y : Word} (a p b q : ℕ)
    (h : Clean M x y (a*(x.length+1)^p)) :
    b*(y.length+1)^q + (a*(x.length+1)^p + 1) ≤
      ((a+1)+b*(a+1)^q)*(x.length+1)^(p+(p+1)*q) := by
  let u := x.length + 1
  have hu : 1 ≤ u := Nat.succ_pos _
  have ha : y.length + 1 ≤ (a+1)*u^(p+1) :=
    le_trans (Nat.succ_le_succ (CleanBounds.output_bound M _ _ _ (forget h)))
      (CleanBounds.bump _ a p)
  have hM : a*u^p + 1 ≤ (a+1) * u^(p + (p+1)*q) := by
    calc
      _ ≤ (a+1)*u^p := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add_left (Nat.one_le_pow _ _ hu) _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (Nat.le_add_right _ _))
  have hN : b*(y.length+1)^q ≤ (b*(a+1)^q) * u^(p + (p+1)*q) := by
    calc
      _ ≤ b*((a+1)*u^(p+1))^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
      _ = (b*(a+1)^q) * u^((p+1)*q) := by rw [mul_pow, pow_mul, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (Nat.le_add_left _ _))
  rw [Nat.add_mul,Nat.add_comm _ (a * _ + 1)]
  exact Nat.add_le_add hM hN

private theorem compose {ι : Type} {x y z : ι → Word} (h : PolyClean x y) (g : PolyTransduces y z) :
    PolyTransduces x z := by
  obtain ⟨s,M,a,p,run⟩ := h
  obtain ⟨r,N,b,q,run'⟩ := g
  refine ⟨s+r+1, join M N, (a+1)+b*(a+1)^q, p+(p+1)*q, fun i => ?_⟩
  exact bind M N _ _ _ _ _ _ (run i) (run' i) (clock a p b q (run i))

private theorem compose_clean {ι : Type} {x y z : ι → Word} (h : PolyClean x y) (g : PolyClean y z) :
    PolyClean x z := by
  obtain ⟨s,M,a,p,run⟩ := h
  obtain ⟨r,N,b,q,run'⟩ := g
  refine ⟨s+r+1, join M N, (a+1)+b*(a+1)^q, p+(p+1)*q, fun i => ?_⟩
  exact bind_clean M N _ _ _ _ _ _ (run i) (run' i) (clock a p b q (run i))

end CleanBind

namespace UnaryGenerator

open PEqualBQP.UniformLanguages Turing

-- A finite script expands to a TM0 with one state per instruction and one halt state.
private inductive Cmd where
  | scan (d : Dir)
  | move (d : Dir)
  | put (b : Bool)

private abbrev Code := List Cmd
private abbrev Config (s : ℕ) := TM0.Cfg (Option Bool) (Fin (s+1))
private abbrev Store := Tape (Option Bool)

private def pc (p r : Code) : Fin (p.length+1) := ⟨p.length - r.length, by omega⟩
private def next {s : ℕ} (q : Fin (s+1)) : Fin (s+1) := ⟨min (q.val + 1) s, by omega⟩

private def machine (p : Code) : Machine p.length := fun q a =>
  match p[q.val]? with
  | none => none
  | some (.move d) => some (next q, .move d)
  | some (.put b) => some (next q, .write (some b))
  | some (.scan d) =>
    match a with
    | some _ => some (q, .move d)
    | none => some (next q, .write none)

private def cfg (p r : Code) (t : Store) : Config p.length := ⟨pc p r, t⟩

private abbrev tick (p : Code) (v : Option (Config p.length)) := v.bind (TM0.step (machine p))

private def runs (p : Code) (r : Code) (t : Store) (r' : Code) (t' : Store) (k : ℕ) : Prop :=
  (tick p)^[k] (some (cfg p r t)) = some (cfg p r' t')

private theorem chain {p r r' r'' : Code} {t t' t'' : Store} {k j : ℕ}
    (h : runs p r t r' t' k) (h' : runs p r' t' r'' t'' j) :
    runs p r t r'' t'' (j+k) := by
  unfold runs at *
  rw [Function.iterate_add_apply, h, h']

private theorem fetch {p r : Code} {c : Cmd} (h : (c :: r) <:+ p) :
    p[(pc p (c :: r)).val]? = some c := by
  obtain ⟨a,rfl⟩ := h
  have hv : (pc (a ++ c :: r) (c :: r)).val = a.length := by
    simp [pc]
  rw [hv, List.getElem?_append_right (le_refl _)]
  simp

private theorem advance {p r : Code} {c : Cmd} (h : (c :: r) <:+ p) :
    next (pc p (c :: r)) = pc p r := by
  have ht := h.length_le
  rw [List.length_cons] at ht
  apply Fin.ext
  simp only [pc, next, List.length_cons]
  omega

private theorem move {p r : Code} {d : Dir} (h : (Cmd.move d :: r) <:+ p) (t : Store) :
    runs p (.move d :: r) t r (t.move d) 1 := by
  change (machine p (pc p (.move d :: r)) t.head).map _ = _
  simp only [machine, fetch h, advance h]
  rfl

private theorem put {p r : Code} {b : Bool} (h : (Cmd.put b :: r) <:+ p) (t : Store) :
    runs p (.put b :: r) t r (t.write (some b)) 1 := by
  change (machine p (pc p (.put b :: r)) t.head).map _ = _
  simp only [machine, fetch h, advance h]
  rfl

private theorem scan_more {p r : Code} {d : Dir} (h : (Cmd.scan d :: r) <:+ p)
    (t : Store) {b : Bool} (ht : t.head = some b) :
    runs p (.scan d :: r) t (.scan d :: r) (t.move d) 1 := by
  change (machine p (pc p (.scan d :: r)) t.head).map _ = _
  have hm : machine p (pc p (.scan d :: r)) t.head =
      some (pc p (.scan d :: r), .move d) := by simp only [machine, fetch h, ht]
  rw [hm]
  rfl

private theorem scan_empty {p r : Code} {d : Dir} (h : (Cmd.scan d :: r) <:+ p)
    (t : Store) (ht : t.head = none) : runs p (.scan d :: r) t r t 1 := by
  change (machine p (pc p (.scan d :: r)) t.head).map _ = _
  have hm : machine p (pc p (.scan d :: r)) t.head =
      some (pc p r, .write t.head) := by simp only [machine, fetch h, ht, advance h]
  rw [hm]
  change some (⟨pc p r,t.write t.head⟩ : Config p.length) = _
  rw [Tape.write_self]
  rfl

private theorem halt (p : Code) (t : Store) : TM0.step (machine p) (cfg p [] t) = none := by
  simp [TM0.step, machine, cfg, pc]

-- l is the word to the left in nearest-first order. At an empty boundary the head is blank.
private def right (l r : Word) : Store := Tape.mk₂ (l.map some) (r.map some)
private def left (l r : Word) : Store :=
  ⟨(ListBlank.mk (l.map some)).head, (ListBlank.mk (l.map some)).tail, ListBlank.mk (r.map some)⟩

private theorem turn_left (l r : Word) : (right l r).move .left = left l r := by
  simp only [right, left, Tape.mk₂, Tape.move, Tape.mk', ListBlank.cons_head_tail]

private theorem turn_right (l r : Word) : (left l r).move .right = right l r := by
  rw [← turn_left, Tape.move_left_right]

private theorem scan_right {p r : Code} (h : (Cmd.scan .right :: r) <:+ p) (l x : Word) :
    runs p (.scan .right :: r) (right l x) r (right (x.reverse ++ l) []) (x.length+1) := by
  induction x generalizing l with
  | nil => exact scan_empty h _ rfl
  | cons b x ih =>
    have hs : runs p (.scan .right :: r) (right l (b::x)) (.scan .right :: r)
        (right (b::l) x) 1 := scan_more h _ (b := b) rfl
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      using chain hs (ih (b::l))

private theorem scan_left {p r : Code} (h : (Cmd.scan .left :: r) <:+ p) (x rgt : Word) :
    runs p (.scan .left :: r) (left x rgt) r (left [] (x.reverse ++ rgt)) (x.length+1) := by
  induction x generalizing rgt with
  | nil => exact scan_empty h _ rfl
  | cons b x ih =>
    have hs : runs p (.scan .left :: r) (left (b::x) rgt) (.scan .left :: r)
        (left x (b::rgt)) 1 := scan_more h _ (b := b) rfl
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      using chain hs (ih (b::rgt))

private def emit (d : Dir) : Word → Code
  | [] => []
  | b::xs => .put b :: .move d :: emit d xs

private theorem emit_right {p r : Code} (x l : Word) (h : (emit .right x ++ r) <:+ p) :
    runs p (emit .right x ++ r) (right l []) r (right (x.reverse ++ l) []) (2*x.length) := by
  induction x generalizing l with
  | nil => rfl
  | cons b x ih =>
    have h1 : (Cmd.put b :: .move .right :: (emit .right x ++ r)) <:+ p := h
    have h2 := (List.suffix_cons _ _).trans h1
    have h3 := (List.suffix_cons _ _).trans h2
    have hs : runs p (emit .right (b::x) ++ r) (right l []) (emit .right x ++ r)
        (right (b::l) []) (1+1) := chain (put h1 _) (move h2 _)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.mul_add, Nat.mul_one] using chain hs (ih (b::l) h3)

private theorem emit_left {p r : Code} (x rgt : Word) (h : (emit .left x ++ r) <:+ p) :
    runs p (emit .left x ++ r) (left [] rgt) r (left [] (x.reverse ++ rgt)) (2*x.length) := by
  induction x generalizing rgt with
  | nil => rfl
  | cons b x ih =>
    have h1 : (Cmd.put b :: .move .left :: (emit .left x ++ r)) <:+ p := h
    have h2 := (List.suffix_cons _ _).trans h1
    have h3 := (List.suffix_cons _ _).trans h2
    have hs : runs p (emit .left (b::x) ++ r) (left [] rgt) (emit .left x ++ r)
        (left [] (b::rgt)) (1+1) := chain (put h1 _) (move h2 _)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.mul_add, Nat.mul_one] using chain hs (ih (b::rgt) h3)

private def wrap (a b : Word) : Code :=
  .scan .right :: (emit .right b ++
    (.move .left :: .scan .left :: (emit .left a.reverse ++ [.move .right])))

-- Scan to the first blank, append b, scan left to the preceding blank, prepend a.
-- The extra right move puts the head on the first output symbol even if a is empty.
private theorem wrap_runs (a b x : Word) :
    runs (wrap a b) (wrap a b) (right [] x) [] (right [] (a ++ x ++ b))
      (2*x.length + 2*a.length + 3*b.length + 4) := by
  let p := wrap a b
  let last : Code := [.move .right]
  let lp := emit .left a.reverse ++ last
  let back : Code := .move .left :: .scan .left :: lp
  let rp := emit .right b ++ back
  have h1 : (Cmd.scan .right :: rp) <:+ p := ⟨[],rfl⟩
  have h2 : (emit .right b ++ back) <:+ p := (List.suffix_cons _ _).trans h1
  have h3 : (Cmd.move .left :: .scan .left :: lp) <:+ p :=
    (List.suffix_append _ _).trans h2
  have h4 : (Cmd.scan .left :: lp) <:+ p := (List.suffix_cons _ _).trans h3
  have h5 : (emit .left a.reverse ++ last) <:+ p := (List.suffix_cons _ _).trans h4
  have h6 : (Cmd.move .right :: []) <:+ p := (List.suffix_append _ _).trans h5
  have s1 := scan_right h1 [] x
  rw [List.append_nil] at s1
  have s2 := emit_right b x.reverse h2
  rw [← List.reverse_append] at s2
  have s3 := move h3 (right (x ++ b).reverse [])
  rw [turn_left] at s3
  have s4 := scan_left h4 (x ++ b).reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_append] at s4
  have s5 := emit_left a.reverse (x ++ b) h5
  rw [List.reverse_reverse, ← List.append_assoc, List.length_reverse] at s5
  have s6 := move h6 (left [] (a ++ x ++ b))
  rw [turn_right] at s6
  have h := chain (chain (chain (chain (chain s1 s2) s3) s4) s5) s6
  convert h using 1
  · rfl
  · omega

end UnaryGenerator
namespace ComposedGenerators

open PEqualBQP.UniformLanguages Turing

private theorem clean_wrap {ι : Type} (x : ι → Word) (a b : Word) :
    CleanBind.PolyClean x (fun i => a ++ x i ++ b) := by
  let p := UnaryGenerator.wrap a b
  refine ⟨p.length, UnaryGenerator.machine p, 2*a.length+3*b.length+4, 1, fun i => ?_⟩
  have h0 : UnaryGenerator.cfg p p (UnaryGenerator.right [] (x i)) = TM0.init ((x i).map some) := by
    have hz : UnaryGenerator.pc p p = 0 := by apply Fin.ext; simp [UnaryGenerator.pc]
    unfold UnaryGenerator.cfg
    rw [hz]
    rfl
  have hr := UnaryGenerator.wrap_runs a b (x i)
  change UnaryGenerator.runs p p (UnaryGenerator.right [] (x i)) []
    (UnaryGenerator.right [] (a ++ x i ++ b)) _ at hr
  unfold UnaryGenerator.runs at hr
  rw [h0] at hr
  refine ⟨_,_,?_,hr,UnaryGenerator.halt p _,rfl⟩
  rw [pow_one, Nat.mul_add, Nat.mul_one]
  have hmul := Nat.mul_le_mul_right (x i).length (show 2 ≤ 2*a.length + 3*b.length + 4 by omega)
  omega
end ComposedGenerators
namespace Register

open PEqualBQP.UniformLanguages Turing CleanBind
open UnaryGenerator (right left turn_left turn_right)

variable {s : ℕ}

private def R (q : Fin (s+1)) (l r : Word) : Cfg s := ⟨q, right l r⟩
private def L (q : Fin (s+1)) (l r : Word) : Cfg s := ⟨q, left l r⟩

private def run (M : Machine s) (x y : Cfg s) (k : ℕ) : Prop :=
  (tick M)^[k] (some x) = some y

private theorem chain {M : Machine s} {x y z : Cfg s} {i j : ℕ}
    (f : run M x y i) (g : run M y z j) : run M x z (i+j) := by
  unfold run at *
  rw [Nat.add_comm, Function.iterate_add_apply, f, g]

private theorem moveL {M : Machine s} {q q' : Fin (s+1)} (l r : Word)
    (h : M q (right l r).head = some (q', .move .left)) :
    run M (R q l r) (L q' l r) 1 := by
  change (M q (right l r).head).map _ = _
  rw [h]
  change some (⟨q',(right l r).move .left⟩ : Cfg s) = _
  rw [turn_left]
  rfl

private theorem moveR {M : Machine s} {q q' : Fin (s+1)} (l r : Word)
    (h : M q (left l r).head = some (q', .move .right)) :
    run M (L q l r) (R q' l r) 1 := by
  change (M q (left l r).head).map _ = _
  rw [h]
  change some (⟨q',(left l r).move .right⟩ : Cfg s) = _
  rw [turn_right]
  rfl

-- Count the first i terminators in the finite control, then enter M.
private def embed (i : ℕ) (q : Fin (s+1)) : Fin (i+s+1) := ⟨i+q.val, by omega⟩

private def seek (i : ℕ) (M : Machine s) : Machine (i+s) := fun q a =>
  if h : q.val < i then
    if a = some false then some (⟨q.val+1, by omega⟩, .move .right)
    else some (q, .move .right)
  else (M ⟨q.val-i,by omega⟩ a).map (fun p => (embed i p.1,p.2))

private theorem seek_step (i : ℕ) (M : Machine s) (q : Fin (s+1)) (a : Option Bool) :
    seek i M (embed i q) a = (M q a).map (fun p => (embed i p.1,p.2)) := by
  have h : ¬ (embed i q).val < i := by simp only [embed]; omega
  simp only [seek,dite_eq_right h]
  have e : (⟨(embed i q).val-i,by simp only [embed]; omega⟩ : Fin (s+1)) = q := by
    apply Fin.ext
    simp only [embed]
    omega
  rw [e]

private def countAt (s i j : ℕ) (h : j ≤ i) : Fin (i+s+1) := ⟨j, by omega⟩

private theorem cross (M : Machine s) (i j : ℕ) (hj : j < i) (n : ℕ) (l r : Word) :
    run (seek i M) (R (countAt s i j hj.le) l (field n ++ r))
      (R (countAt s i (j+1) hj) ((field n).reverse ++ l) r) (field n).length := by
  induction n generalizing l with
  | zero =>
    have hs : seek i M (countAt s i j hj.le) (some false) =
        some (countAt s i (j+1) hj, .move .right) := by
      simp [seek, countAt, hj]
    change (seek i M (countAt s i j hj.le) (some false)).map _ = _
    rw [hs]
    rfl
  | succ n ih =>
    have hs : seek i M (countAt s i j hj.le) (some true) =
        some (countAt s i j hj.le, .move .right) := by
      simp [seek,countAt,hj]
    have h : run (seek i M)
        (R (countAt s i j hj.le) l (true :: (field n ++ r)))
        (R (countAt s i j hj.le) (true::l) (field n ++ r)) 1 := by
      change (seek i M (countAt s i j hj.le) (some true)).map _ = _
      rw [hs]
      rfl
    have he : field (n+1) = true :: field n := by rw [field,List.replicate_succ]; rfl
    rw [he, List.cons_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.length_cons, Nat.add_comm (field n).length 1]
    exact chain h (ih (true :: l))

private theorem seek_fields (M : Machine s) (i : ℕ) (xs : List ℕ) (j : ℕ)
    (hj : j+xs.length = i) (l r : Word) :
    run (seek i M)
      (R (countAt s i j (by omega)) l (xs.flatMap field ++ r))
      (R (embed i (0 : Fin (s+1))) ((xs.flatMap field).reverse ++ l) r)
      (xs.flatMap field).length := by
  induction xs generalizing j l with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hj
    subst j
    rfl
  | cons n xs ih =>
    rw [List.length_cons] at hj
    have h₁ := cross M i j (by omega) n l (xs.flatMap field ++ r)
    have h₂ := ih (j+1) (by omega) ((field n).reverse ++ l)
    rw [List.flatMap_cons, List.append_assoc, List.reverse_append,
      List.append_assoc, List.length_append]
    exact chain h₁ h₂

private theorem seek_clean (i : ℕ) (M : Machine s) (xs : List ℕ) (hx : xs.length = i)
    (r y : Word) (t k : ℕ) (z : Cfg s)
    (h : run M (R 0 (xs.flatMap field).reverse r) z k)
    (hh : TM0.step M z = none) (hy : z.Tape = Tape.mk₁ (y.map some))
    (ht : (xs.flatMap field).length + k ≤ t) :
    Clean (seek i M) (xs.flatMap field ++ r) y t := by
  have h₀ := seek_fields M i xs 0 (by omega) [] r
  rw [List.append_nil] at h₀
  have h₁ := sim M (seek i M) (embed i) (by
    intro q a j u hu
    rw [seek_step,hu]
    rfl) _ _ _ h
  have h₂ : run (seek i M)
      (R (embed i (0 : Fin (s+1))) (xs.flatMap field).reverse r) (liftCfg (embed i) z) k := h₁
  refine ⟨_, liftCfg (embed i) z, ht, chain h₀ h₂, ?_, hy⟩
  have hn : M z.q z.Tape.head = none := by
    simpa only [TM0.step,Option.map_eq_none_iff] using hh
  change (seek i M (embed i z.q) z.Tape.head).map _ = none
  rw [seek_step,hn]
  rfl

end Register

namespace Register
open PEqualBQP.UniformLanguages Turing CleanBind

-- Carry a new symbol from the right edge of the prefix to the left,
-- writing the previous carry and picking up the next one on every step.
private def carry (b : Bool) : Fin 6 := if b then 2 else 1
private def relay (b : Bool) : Fin 6 := if b then 4 else 3

private def push (b : Bool) : Machine 5 := fun q a =>
  match q.val with
  | 0 => some (carry b, .move .left)
  | 1 => some (match a with | none => 5 | some d => relay d, .write (some false))
  | 2 => some (match a with | none => 5 | some d => relay d, .write (some true))
  | 3 => some (1, .move .left)
  | 4 => some (2, .move .left)
  | _ => none

private theorem carry_run (b d : Bool) (l r : Word) :
    run (push b) (L (carry d) l r) (R 5 [] (l.reverse ++ d::r)) (2*l.length+1) := by
  induction l generalizing d r with
  | nil => cases d <;> rfl
  | cons a l ih =>
    have h : run (push b) (L (carry d) (a::l) r) (L (carry a) l (d::r)) 2 := by
      cases a <;> cases d <;> rfl
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      show 2*(l.length+1)+1 = 2+(2*l.length+1) by omega]
    exact chain h (ih a (d::r))

private theorem push_run (b : Bool) (p r : Word) :
    run (push b) (R 0 p.reverse r) (R 5 [] (p ++ b::r)) (2*p.length+2) := by
  have h : run (push b) (R 0 p.reverse r) (L (carry b) p.reverse r) 1 :=
    moveL _ _ rfl
  have h' := carry_run b b p.reverse r
  rw [List.reverse_reverse, List.length_reverse] at h'
  rw [show 2*p.length+2 = 1+(2*p.length+1) by omega]
  exact chain h h'

-- Pull each prefix bit one place to the right. If keepZero is enabled,
-- a false first symbol denotes an empty unary register and stays untouched.
private def pop (keepZero : Bool) : Machine 9 := fun q a =>
  match q.val with
  | 0 => if keepZero && decide (a = some false) then some (9, .move .left)
         else some (1, .move .left)
  | 1 =>
    match a with
    | none => some (5, .move .right)
    | some d => some (if d then 3 else 2, .move .right)
  | 2 => some (4, .write (some false))
  | 3 => some (4, .write (some true))
  | 4 => some (8, .move .left)
  | 5 => some (6, .write none)
  | 6 => some (7, .move .right)
  | 8 => some (1, .move .left)
  | 9 => if a.isSome then some (9, .move .left) else some (7, .move .right)
  | _ => none

private theorem pull (z b : Bool) (l r : Word) :
    run (pop z) (R 8 l (b::r)) (R 7 [] (l.reverse ++ r)) (4*l.length+4) := by
  induction l generalizing b r with
  | nil =>
    have he : ListBlank.mk [none] = ListBlank.mk ([] : List (Option Bool)) :=
      Quotient.sound (show BlankRel [none] ([] : List (Option Bool)) from Or.inr ⟨1,rfl⟩)
    have h₀ : run (pop z) (R 8 [] (b::r)) (L 1 [] (b::r)) 1 := moveL _ _ rfl
    have h₁ : run (pop z) (L 1 [] (b::r)) (R 5 [] (b::r)) 1 := moveR _ _ rfl
    have h₂ : run (pop z) (R 5 [] (b::r)) (R 7 [] r) 2 := by
      change some (⟨7,Tape.mk' (ListBlank.mk [none]) (ListBlank.mk (r.map some))⟩ : Cfg 9) = _
      rw [he]
      rfl
    exact chain (i := 2) (j := 2) (chain (i := 1) (j := 1) h₀ h₁) h₂
  | cons a l ih =>
    have h : run (pop z) (R 8 (a::l) (b::r)) (R 8 l (a::a::r)) 4 := by
      cases a <;> rfl
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      show 4*(l.length+1)+4 = 4+(4*l.length+4) by omega]
    exact chain h (ih a (a::r))

private theorem pop_run (z b : Bool) (p r : Word) (h : z = false ∨ b = true) :
    run (pop z) (R 0 p.reverse (b::r)) (R 7 [] (p ++ r)) (4*p.length+4) := by
  have e : tick (pop z) (some (R 0 p.reverse (b::r))) =
      tick (pop z) (some (R 8 p.reverse (b::r))) := by
    rcases h with rfl | rfl
    · rfl
    · cases z <;> rfl
  have hr := pull z b p.reverse r
  rw [List.reverse_reverse, List.length_reverse] at hr
  unfold run at hr ⊢
  rw [Function.iterate_succ_apply] at hr ⊢
  rw [e, hr]

private theorem back (l r : Word) :
    run (pop true) (L 9 l r) (R 7 [] (l.reverse ++ r)) (l.length+1) := by
  induction l generalizing r with
  | nil => exact moveR _ _ rfl
  | cons b l ih =>
    have h : run (pop true) (L 9 (b::l) r) (L 9 l (b::r)) 1 := rfl
    rw [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, show l.length+1+1 = 1+(l.length+1) by omega]
    exact chain h (ih (b::r))

private theorem keep_run (p r : Word) :
    run (pop true) (R 0 p.reverse (false::r)) (R 7 [] (p ++ false::r)) (p.length+2) := by
  have h : run (pop true) (R 0 p.reverse (false::r)) (L 9 p.reverse (false::r)) 1 :=
    moveL _ _ rfl
  have h' := back p.reverse (false::r)
  rw [List.reverse_reverse, List.length_reverse] at h'
  rw [show p.length+2 = 1+(p.length+1) by omega]
  exact chain h h'

end Register

namespace Register

open PEqualBQP.UniformLanguages Turing CleanBind

private theorem insert_clean (i : ℕ) (xs : List ℕ) (hx : xs.length = i) (b : Bool) (r : Word) :
    Clean (seek i (push b)) (xs.flatMap field ++ r) (xs.flatMap field ++ b::r)
      (3*((xs.flatMap field ++ r).length+1)^1) := by
  refine seek_clean i (push b) xs hx r _ _ _ _ (push_run b (xs.flatMap field) r) rfl rfl ?_
  rw [pow_one, List.length_append]
  omega

private theorem delete_clean (i : ℕ) (xs : List ℕ) (hx : xs.length = i) (b : Bool) (r : Word) :
    Clean (seek i (pop false)) (xs.flatMap field ++ b::r) (xs.flatMap field ++ r)
      (5*((xs.flatMap field ++ b::r).length+1)^1) := by
  refine seek_clean i (pop false) xs hx (b::r) _ _ _ _
    (pop_run false b (xs.flatMap field) r (Or.inl rfl)) rfl rfl ?_
  rw [pow_one, List.length_append]
  omega

private theorem dec_clean (i : ℕ) (xs : List ℕ) (hx : xs.length = i) (m : ℕ) (r : Word) :
    Clean (seek i (pop true)) (xs.flatMap field ++ (field m ++ r))
      (xs.flatMap field ++ (field (m-1) ++ r))
      (5*((xs.flatMap field ++ (field m ++ r)).length+1)^1) := by
  rw [pow_one, List.length_append]
  cases m with
  | zero =>
    refine seek_clean i (pop true) xs hx (false::r) _ _ _ _
      (keep_run (xs.flatMap field) r) rfl rfl ?_
    omega
  | succ m =>
    have he : field (m+1) = true :: field m := by rw [field,List.replicate_succ]; rfl
    rw [he, List.cons_append, Nat.add_sub_cancel]
    refine seek_clean i (pop true) xs hx (true::(field m ++ r)) _ _ _ _
      (pop_run true true (xs.flatMap field) (field m ++ r) (Or.inr rfl)) rfl rfl ?_
    omega

variable {ι : Type}

private theorem insert_after (i : ℕ) (xs : ι → List ℕ) (hx : ∀ j, (xs j).length = i)
    (b : Bool) (r : ι → Word) :
    PolyClean (fun j => (xs j).flatMap field ++ r j)
      (fun j => (xs j).flatMap field ++ b :: r j) :=
  ⟨i+5, seek i (push b), 3, 1, fun j => insert_clean i (xs j) (hx j) b (r j)⟩

private theorem delete_after (i : ℕ) (xs : ι → List ℕ) (hx : ∀ j, (xs j).length = i)
    (b : ι → Bool) (r : ι → Word) :
    PolyClean (fun j => (xs j).flatMap field ++ b j :: r j)
      (fun j => (xs j).flatMap field ++ r j) :=
  ⟨i+9, seek i (pop false), 5, 1, fun j => delete_clean i (xs j) (hx j) (b j) (r j)⟩

private theorem increment (i : ℕ) (xs : ι → List ℕ) (hx : ∀ j, (xs j).length = i)
    (m : ι → ℕ) (r : ι → Word) :
    PolyClean (fun j => (xs j).flatMap field ++ (field (m j) ++ r j))
      (fun j => (xs j).flatMap field ++ (field (m j + 1) ++ r j)) := by
  simpa only [field, List.replicate_succ, List.cons_append] using
    insert_after i xs hx true (fun j => field (m j) ++ r j)

private theorem decrement (i : ℕ) (xs : ι → List ℕ) (hx : ∀ j, (xs j).length = i)
    (m : ι → ℕ) (r : ι → Word) :
    PolyClean (fun j => (xs j).flatMap field ++ (field (m j) ++ r j))
      (fun j => (xs j).flatMap field ++ (field (m j - 1) ++ r j)) :=
  ⟨i+9, seek i (pop true), 5, 1, fun j => dec_clean i (xs j) (hx j) (m j) (r j)⟩

end Register






namespace CleanLoop

open PEqualBQP.UniformLanguages Turing CleanBind

-- State zero inspects the first symbol before entering the body.
-- Old states are shifted by one. At the old halt an identity write returns to zero.
private def loop {s : ℕ} (M : Machine s) : Machine (s+1) := fun q a =>
  Fin.cases
    (if a = some true then some ((0 : Fin (s+1)).succ, .write a) else none)
    (fun r =>
      match M r a with
      | some (j,u) => some (j.succ,u)
      | none => some (0,.write a)) q

private def start (s : ℕ) (x : Word) : Cfg (s+1) := TM0.init (x.map some)

private theorem guard_false {s : ℕ} (M : Machine s) (x : Word) (h : x.head? ≠ some true) :
    TM0.step (loop M) (start s x) = none := by
  cases x with
  | nil => rfl
  | cons b x =>
    cases b with
    | false => rfl
    | true => exact (h rfl).elim

private theorem enter {s : ℕ} (M : Machine s) (x : Word) (h : x.head? = some true) :
    tick (loop M) (some (start s x)) =
      some (liftCfg Fin.succ (TM0.init (x.map some) : Cfg s)) := by
  cases x with
  | nil => cases h
  | cons b x =>
    cases b with
    | false => cases h
    | true => rfl

private theorem same_step {s : ℕ} (M : Machine s) (q a j u) (h : M q a = some (j,u)) :
    loop M q.succ a = some (j.succ,u) := by
  simp [loop,h]

private theorem return_to_guard {s : ℕ} (M : Machine s) (z : Cfg s) (y : Word)
    (hh : TM0.step M z = none) (hy : z.Tape = Tape.mk₁ (y.map some)) :
    tick (loop M) (some (liftCfg Fin.succ z)) = some (start s y) := by
  have hm : M z.q z.Tape.head = none := by
    simpa only [TM0.step,Option.map_eq_none_iff] using hh
  have h : loop M z.q.succ z.Tape.head = some (0,.write z.Tape.head) := by
    simp [loop,hm]
  change (loop M z.q.succ z.Tape.head).map _ = _
  rw [h]
  change some (⟨0,z.Tape.write z.Tape.head⟩ : Cfg (s+1)) = _
  rw [Tape.write_self,hy]
  rfl

private theorem one_round {s : ℕ} (M : Machine s) (x y : Word) (t : ℕ)
    (go : x.head? = some true) (body : Clean M x y t) :
    ∃ k, k ≤ t ∧ (tick (loop M))^[k+2] (some (start s x)) = some (start s y) := by
  obtain ⟨k,z,hk,he,hh,hy⟩ := body
  have run := sim M (loop M) Fin.succ (same_step M) (TM0.init (x.map some)) z k he
  refine ⟨k,hk,?_⟩
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply _ k,
    enter M x go,run,return_to_guard M z y hh hy]

-- The trajectory is a proof witness. The machine never reads k, the time bounds, or x.
private theorem traverse {s : ℕ} (M : Machine s) (x : ℕ → Word) (t : ℕ → ℕ) (k : ℕ)
    (go : ∀ i < k, (x i).head? = some true)
    (body : ∀ i < k, Clean M (x i) (x (i+1)) (t i)) :
    ∃ m, m ≤ ∑ i ∈ Finset.range k, (t i + 2) ∧
      (tick (loop M))^[m] (some (start s (x 0))) = some (start s (x k)) := by
  induction k with
  | zero => exact ⟨0,Nat.zero_le _,rfl⟩
  | succ k ih =>
    obtain ⟨m,hm,run⟩ := ih (fun i hi => go i (by omega)) (fun i hi => body i (by omega))
    obtain ⟨l,hl,r⟩ := one_round M (x k) (x (k+1)) (t k) (go k (by omega)) (body k (by omega))
    refine ⟨l+2+m,?_,?_⟩
    · rw [Finset.sum_range_succ]
      omega
    · rw [Function.iterate_add_apply,run,r]

private theorem trajectory_sum {s : ℕ} (M : Machine s) (x : ℕ → Word) (t : ℕ → ℕ) (k : ℕ)
    (go : ∀ i < k, (x i).head? = some true)
    (stop : (x k).head? ≠ some true)
    (body : ∀ i < k, Clean M (x i) (x (i+1)) (t i)) :
    Clean (loop M) (x 0) (x k) (∑ i ∈ Finset.range k, (t i + 2)) := by
  obtain ⟨m, hm, run⟩ := traverse M x t k go body
  exact ⟨m,start s (x k),hm,run,guard_false M (x k) stop,rfl⟩

private theorem trajectory {s : ℕ} (M : Machine s) (x : ℕ → Word) (k t : ℕ)
    (go : ∀ i < k, (x i).head? = some true)
    (stop : (x k).head? ≠ some true)
    (body : ∀ i < k, Clean M (x i) (x (i+1)) t) :
    Clean (loop M) (x 0) (x k) (k*(t+2)) := by
  simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    using trajectory_sum M x (fun _ => t) k go stop body

private theorem clean_mono {s : ℕ} {M : Machine s} {x y : Word} {t t' : ℕ}
    (h : Clean M x y t) (ht : t ≤ t') : Clean M x y t' := by
  obtain ⟨k,z,hk,he,hh,hy⟩ := h
  exact ⟨k,z,le_trans hk ht,he,hh,hy⟩

private theorem poly_trajectory {ι : Type} {s : ℕ} (M : Machine s) (x : ι → ℕ → Word)
    (k : ι → ℕ) (c d a p : ℕ)
    (go : ∀ i, ∀ j < k i, (x i j).head? = some true)
    (stop : ∀ i, (x i (k i)).head? ≠ some true)
    (count : ∀ i, k i ≤ c*((x i 0).length+1)^d)
    (body : ∀ i, ∀ j < k i, Clean M (x i j) (x i (j+1)) (a*((x i 0).length+1)^p)) :
    PolyClean (fun i => x i 0) (fun i => x i (k i)) := by
  refine ⟨s+1,loop M,c*(a+2),d+p,fun i => ?_⟩
  apply clean_mono (trajectory M (x i) (k i) _ (go i) (stop i) (body i))
  let n := (x i 0).length + 1
  have hp : 1 ≤ n^p := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have ht : a*n^p + 2 ≤ (a+2)*n^p := by rw [Nat.add_mul]; omega
  calc
    _ ≤ c*n^d * ((a+2)*n^p) := Nat.mul_le_mul (count i) ht
    _ = c*(a+2)*n^(d+p) := by rw [pow_add]; ring

-- Only the configurations actually reached with a true guard need a body specification.
private abbrev Edge {ι : Type} (k : ι → ℕ) := {e : ι × ℕ // e.2 < k e.1}

private theorem poly_of_bounded_words {ι : Type} (x : ι → ℕ → Word) (k : ι → ℕ)
    (go : ∀ i, ∀ j < k i, (x i j).head? = some true)
    (stop : ∀ i, (x i (k i)).head? ≠ some true)
    (count : ∃ c d : ℕ, ∀ i, k i ≤ c*((x i 0).length+1)^d)
    (width : ∃ b q : ℕ, ∀ i, ∀ j < k i, (x i j).length+1 ≤ b*((x i 0).length+1)^q)
    (body : PolyClean (fun e : Edge k => x e.val.1 e.val.2)
        (fun e : Edge k => x e.val.1 (e.val.2+1))) :
    PolyClean (fun i => x i 0) (fun i => x i (k i)) := by
  obtain ⟨c,d,hcount⟩ := count
  obtain ⟨b,q,hwidth⟩ := width
  obtain ⟨s,M,a,p,hrun⟩ := body
  apply poly_trajectory M x k c d (a*b^p) (q*p) go stop hcount
  intro i j hj
  apply clean_mono (hrun ⟨(i,j),hj⟩)
  calc
    _ ≤ a*(b*((x i 0).length+1)^q)^p :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hwidth i j hj) p)
    _ = a*b^p * ((x i 0).length+1)^(q*p) := by rw [mul_pow,pow_mul,mul_assoc]

end CleanLoop

namespace CleanBranch

open PEqualBQP.UniformLanguages Turing CleanBind

-- A disjoint copy of each machine, with state zero reserved to inspect the input.
private def yes {s : ℕ} (r : ℕ) (q : Fin (s+1)) : Fin (s+r+2+1) := ⟨1+q.val,by omega⟩
private def no (s : ℕ) {r : ℕ} (q : Fin (r+1)) : Fin (s+r+2+1) := ⟨s+2+q.val,by omega⟩

private def branch {s r : ℕ} (M : Machine s) (N : Machine r) : Machine (s+r+2) := fun q a =>
  if ha : q.val = 0 then
    if a = some true then some (yes r (0:Fin (s+1)), .write a)
    else some (no s (0:Fin (r+1)), .write a)
  else if hb : q.val < s+2 then
    (M ⟨q.val-1,by omega⟩ a).map (fun u => (yes r u.1,u.2))
  else (N ⟨q.val-(s+2),by omega⟩ a).map (fun u => (no s u.1,u.2))

private theorem on_yes {s r : ℕ} (M : Machine s) (N : Machine r) (q : Fin (s+1)) (a : Option Bool) :
    branch M N (yes r q) a = (M q a).map (fun u => (yes r u.1,u.2)) := by
  have ha : (yes r q).val ≠ 0 := by simp only [yes]; omega
  have hb : (yes r q).val < s+2 := by simp only [yes]; omega
  simp only [branch, dite_eq_right ha, dite_eq_left hb]
  have hq : (⟨(yes r q).val-1,by simp only [yes]; omega⟩ : Fin (s+1)) = q := by
    apply Fin.ext
    simp [yes]
  rw [hq]

private theorem on_no {s r : ℕ} (M : Machine s) (N : Machine r) (q : Fin (r+1)) (a : Option Bool) :
    branch M N (no s q) a = (N q a).map (fun u => (no s u.1,u.2)) := by
  have ha : (no s q).val ≠ 0 := by simp only [no]; omega
  have hb : ¬ (no s q).val < s+2 := by simp only [no]; omega
  simp only [branch,dite_eq_right ha,dite_eq_right hb]
  have hq : (⟨(no s q).val-(s+2),by simp only [no]; omega⟩ : Fin (r+1)) = q := by
    apply Fin.ext
    simp [no]
  rw [hq]

private theorem dispatch {s n : ℕ} (M : Machine s) (P : Machine n) (f : Fin (s+1) → Fin (n+1))
    (x y : Word) (t : ℕ)
    (start : P 0 (Tape.mk₁ (x.map some)).head =
      some (f 0, .write (Tape.mk₁ (x.map some)).head))
    (next : ∀ q a, P (f q) a = (M q a).map (fun u => (f u.1,u.2)))
    (run : Clean M x y t) : Clean P x y (t+1) := by
  obtain ⟨k,z,hk,he,hh,hy⟩ := run
  have h0 : tick P (some (TM0.init (x.map some))) =
      some (liftCfg f (TM0.init (x.map some) : Cfg s)) := by
    change (P 0 (Tape.mk₁ (x.map some)).head).map _ = _
    rw [start]
    change some (⟨f 0,(Tape.mk₁ (x.map some)).write (Tape.mk₁ (x.map some)).head⟩ : Cfg n) = _
    rw [Tape.write_self]
    rfl
  have h1 := sim M P f (by
    intro q c j u h
    rw [next,h]
    rfl) (TM0.init (x.map some)) z k he
  refine ⟨k+1,liftCfg f z,by omega,?_,?_,hy⟩
  · rw [Function.iterate_succ_apply,h0,h1]
  · have hz : M z.q z.Tape.head = none := by
      simpa only [TM0.step,Option.map_eq_none_iff] using hh
    change (P (f z.q) z.Tape.head).map _ = none
    rw [next,hz]
    rfl

private theorem pad_time (n a b p q : ℕ) (hab : a ≤ b) (hpq : p ≤ q) :
    a*(n+1)^p+1 ≤ (b+1)*(n+1)^q := by
  have h1 := Nat.mul_le_mul hab (Nat.pow_le_pow_right (Nat.succ_pos n) hpq)
  have h2 := Nat.one_le_pow q (n+1) (Nat.succ_pos n)
  rw [Nat.add_mul,one_mul]
  exact Nat.add_le_add h1 h2

private theorem by_head {ι : Type} (x y : ι → Word)
    (ht : PolyClean (fun i : {i // (x i).head? = some true} => x i.val) (fun i => y i.val))
    (hf : PolyClean (fun i : {i // (x i).head? ≠ some true} => x i.val) (fun i => y i.val)) :
    PolyClean x y := by
  obtain ⟨s,M,a,p,yesRun⟩ := ht
  obtain ⟨r,N,b,q,noRun⟩ := hf
  refine ⟨s+r+2,branch M N,a+b+1,p+q,fun i => ?_⟩
  by_cases h : (x i).head? = some true
  · apply CleanLoop.clean_mono _ (pad_time (x i).length a (a+b) p (p+q)
      (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    apply dispatch M (branch M N) (yes r) _ _ _ _ (on_yes M N) (yesRun ⟨i,h⟩)
    have he : (Tape.mk₁ ((x i).map some)).head = some true := by
      generalize x i = w at *
      cases w with
      | nil => cases h
      | cons bit w => exact h
    rw [he]
    rfl
  · apply CleanLoop.clean_mono _ (pad_time (x i).length b (a+b) q (p+q)
      (Nat.le_add_left _ _) (Nat.le_add_left _ _))
    apply dispatch N (branch M N) (no s) _ _ _ _ (on_no M N) (noRun ⟨i,h⟩)
    have he : (Tape.mk₁ ((x i).map some)).head ≠ some true := by
      generalize x i = w at *
      cases w with
      | nil => exact h
      | cons bit w => exact h
    simp only [branch, Fin.val_zero,dite_eq_left (rfl : (0:ℕ) = 0),ite_eq_right he]

-- Remove a flag in two steps. Erasing before moving restores the all-blank left tape.
private def strip : Machine 2 := fun q _ =>
  match q.val with
  | 0 => some (1,.write none)
  | 1 => some (2,.move .right)
  | _ => none

private theorem remove_flag {ι : Type} (b : ι → Bool) (x : ι → Word) :
    PolyClean (fun i => b i :: x i) x := by
  refine ⟨2,strip,2,0,fun i => ?_⟩
  let z : Cfg 2 := ⟨2,Tape.mk₂ [none] ((x i).map some)⟩
  refine ⟨2,z,by simp,rfl,rfl,?_⟩
  have hb : ListBlank.mk ([none] : List (Option Bool)) = ListBlank.mk [] :=
    ListBlank.cons_head_tail (ListBlank.mk [])
  change Tape.mk' (ListBlank.mk [none]) (ListBlank.mk ((x i).map some)) = _
  rw [hb]
  rfl

private theorem restrict {ι κ : Type} {x y : ι → Word} (h : PolyClean x y) (f : κ → ι) :
    PolyClean (fun i => x (f i)) (fun i => y (f i)) := by
  obtain ⟨s,M,c,p,run⟩ := h
  exact ⟨s,M,c,p,fun i => run (f i)⟩

end CleanBranch

namespace CleanLoop

open PEqualBQP.UniformLanguages CleanBind CleanBranch

private abbrev Reach {ι : Type} (k : ι → ℕ) := {e : ι × ℕ // e.2 ≤ k e.1}

-- Guard checks must be implemented by one machine over all reachable words.
-- Evaluate the guard at the start and after each body execution, including the last.
private theorem poly_guarded {ι : Type} (x : ι → ℕ → Word) (k : ι → ℕ) (guard : ι → ℕ → Bool)
    (go : ∀ i, ∀ j < k i, guard i j = true) (stop : ∀ i, guard i (k i) = false)
    (count : ∃ c d : ℕ, ∀ i, k i ≤ c*((x i 0).length+1)^d)
    (width : ∃ b q : ℕ, ∀ i, ∀ j < k i, (x i j).length+1 ≤ b*((x i 0).length+1)^q)
    (body : PolyClean (fun e : Edge k => x e.val.1 e.val.2)
        (fun e : Edge k => x e.val.1 (e.val.2+1)))
    (checker : PolyClean (fun e : Reach k => x e.val.1 e.val.2)
        (fun e => guard e.val.1 e.val.2 :: x e.val.1 e.val.2)) :
    PolyClean (fun i => x i 0) (fun i => x i (k i)) := by
  let y (i : ι) (j : ℕ) : Word := guard i j :: x i j
  have init : PolyClean (fun i => x i 0) (fun i => y i 0) :=
    CleanBranch.restrict checker (fun i => ⟨(i,0), Nat.zero_le _⟩)
  have iter : PolyClean (fun e : Edge k => y e.val.1 e.val.2)
      (fun e => y e.val.1 (e.val.2+1)) :=
    compose_clean
      (remove_flag (fun e : Edge k => guard e.val.1 e.val.2) (fun e => x e.val.1 e.val.2))
      (compose_clean body (CleanBranch.restrict checker
        (fun e : Edge k => ⟨(e.val.1,e.val.2+1),e.property⟩)))
  have done : PolyClean (fun i => y i (k i)) (fun i => x i (k i)) :=
    remove_flag (fun i => guard i (k i)) (fun i => x i (k i))
  refine compose_clean init (compose_clean ?_ done)
  apply poly_of_bounded_words y k _ _ _ _ iter
  · intro i j hj
    simp [y,go i j hj]
  · intro i
    simp [y,stop i]
  · obtain ⟨c,d,hc⟩ := count
    refine ⟨c,d,fun i => le_trans (hc i) ?_⟩
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp [y]) _)
  · obtain ⟨b,q,hb⟩ := width
    refine ⟨b+1,q,fun i j hj => ?_⟩
    rw [show (y i j).length = (x i j).length+1 from rfl]
    exact le_trans (Nat.succ_le_succ (hb i j hj))
      (le_trans (pad_time _ b b q q le_rfl le_rfl)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp [y]) _)))

end CleanLoop

namespace CleanBranch

open PEqualBQP.UniformLanguages CleanBind Register

private def remember (b : Bool) : Fin 4 := if b then 2 else 1

-- Start after the last fixed field, remember one bit, rewind, then write only
-- on the blank immediately before the original word.
private def readback : Machine 3 := fun q a =>
  match q.val with
  | 0 => some (remember (a.getD false), .move .left)
  | 1 => if a.isSome then some (1,.move .left) else some (3,.write (some false))
  | 2 => if a.isSome then some (2,.move .left) else some (3,.write (some true))
  | _ => none

private theorem remember_left (b : Bool) (l r : Word) :
    run readback (L (remember b) l r) (R 3 [] (b :: (l.reverse ++ r))) (l.length+1) := by
  induction l generalizing r with
  | nil => cases b <;> rfl
  | cons v l ih =>
    have h : run readback (L (remember b) (v::l) r) (L (remember b) l (v::r)) 1 := by
      cases b <;> rfl
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.one_add] using Register.chain h (ih (v::r))

private theorem readback_run (l r : Word) :
    run readback (R 0 l.reverse r) (R 3 [] (r.headD false :: (l ++ r))) (l.length+2) := by
  have h : run readback (R 0 l.reverse r) (L (remember (r.headD false)) l.reverse r) 1 := by
    apply Register.moveL
    cases r <;> rfl
  have g := remember_left (r.headD false) l.reverse r
  rw [List.reverse_reverse,List.length_reverse] at g
  rw [show l.length+2 = 1+(l.length+1) by omega]
  exact Register.chain h g

private theorem peek {ι : Type} (k : ℕ) (l : ι → List ℕ) (rest : ι → Word)
    (hlen : ∀ i, (l i).length = k) :
    PolyClean (fun i => (l i).flatMap field ++ rest i)
      (fun i => (rest i).headD false :: ((l i).flatMap field ++ rest i)) := by
  refine ⟨k+3,seek k readback,2,1,fun i => ?_⟩
  apply seek_clean k readback (l i) (hlen i) (rest i) _ _ _ _
    (readback_run ((l i).flatMap field) (rest i)) rfl rfl
  rw [List.length_append,pow_one]
  omega

end CleanBranch

namespace Register

open PEqualBQP.UniformLanguages CleanBind CleanLoop

variable {ι : Type}

-- The two scratch fields contain the recovery counter and the retained copy.
private def layout (p : Word) (a b c : ℕ) (r : Word) : Word :=
  field a ++ (field b ++ (p ++ (field c ++ r)))

private theorem drain_step (i : ℕ) (xs : ι → List ℕ) (hx : ∀ j, (xs j).length = i)
    (a c : ι → ℕ) (r : ι → Word) :
    PolyClean (fun j => layout ((xs j).flatMap field) (a j) (a j) (c j) (r j))
      (fun j => layout ((xs j).flatMap field) (a j+1) (a j+1) (c j-1) (r j)) := by
  have h₀ := decrement (i+2) (fun j => a j :: a j :: xs j)
    (by intro j; simp [hx]) c r
  have h₁ := increment 1 (fun j => [a j]) (fun _ => rfl) a
    (fun j => (xs j).flatMap field ++ (field (c j-1) ++ r j))
  have h₂ := increment 0 (fun _ => []) (fun _ => rfl) a
    (fun j => field (a j+1) ++ ((xs j).flatMap field ++ (field (c j-1) ++ r j)))
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
    List.append_assoc] at h₀ h₁ h₂
  exact compose_clean (compose_clean h₀ h₁) h₂

private theorem refill_step (i : ℕ) (xs : ι → List ℕ) (hx : ∀ j, (xs j).length = i)
    (a b c : ι → ℕ) (r : ι → Word) :
    PolyClean (fun j => layout ((xs j).flatMap field) (a j) (b j) (c j) (r j))
      (fun j => layout ((xs j).flatMap field) (a j-1) (b j) (c j+1) (r j)) := by
  have h₀ := increment (i+2) (fun j => a j :: b j :: xs j)
    (by intro j; simp [hx]) c r
  have h₁ := decrement 0 (fun _ => []) (fun _ => rfl) a
    (fun j => field (b j) ++ ((xs j).flatMap field ++ (field (c j+1) ++ r j)))
  simp only [List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_assoc] at h₀ h₁
  exact compose_clean h₀ h₁

private def drain (p r : Word) (m j : ℕ) : Word := layout p j j (m-j) r

private def refill (p r : Word) (m j : ℕ) : Word := layout p (m-j) m j r

private theorem drain_body (i : ℕ) (xs : ι → List ℕ) (hx : ∀ j, (xs j).length = i)
    (m : ι → ℕ) (r : ι → Word) :
    PolyClean (fun e : Edge m => drain ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) e.val.2)
      (fun e => drain ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) (e.val.2+1)) := by
  simpa only [drain, Nat.sub_sub] using
    drain_step i (fun e : Edge m => xs e.val.1) (fun e => hx e.val.1)
      (fun e => e.val.2) (fun e => m e.val.1 - e.val.2) (fun e => r e.val.1)

private theorem refill_body (i : ℕ) (xs : ι → List ℕ) (hx : ∀ j, (xs j).length = i)
    (m : ι → ℕ) (r : ι → Word) :
    PolyClean (fun e : Edge m => refill ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) e.val.2)
      (fun e => refill ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) (e.val.2+1)) := by
  simpa only [refill, Nat.sub_sub] using
    refill_step i (fun e : Edge m => xs e.val.1) (fun e => hx e.val.1)
      (fun e => m e.val.1 - e.val.2) (fun e => m e.val.1) (fun e => e.val.2) (fun e => r e.val.1)

private theorem positive_field (n : ℕ) (hn : 0 < n) (r : Word) :
    (field n ++ r).head? = some true := by
  cases n with
  | zero => omega
  | succ n => rw [field, List.replicate_succ]; rfl

private theorem restore (i : ℕ) (xs : ι → List ℕ) (hx : ∀ j, (xs j).length = i)
    (m : ι → ℕ) (r : ι → Word) :
    PolyClean (fun j => layout ((xs j).flatMap field) (m j) (m j) 0 (r j))
      (fun j => layout ((xs j).flatMap field) 0 (m j) (m j) (r j)) := by
  have h : PolyClean
      (fun j => refill ((xs j).flatMap field) (r j) (m j) 0)
      (fun j => refill ((xs j).flatMap field) (r j) (m j) (m j)) := by
    refine poly_of_bounded_words (fun j => refill ((xs j).flatMap field) (r j) (m j)) m
      ?_ ?_ ?_ ?_ (refill_body i xs hx m r)
    · intro j t ht
      exact positive_field (m j - t) (by omega) _
    · intro j
      simp only [refill,layout,Nat.sub_self]
      exact fun h => Bool.false_ne_true (Option.some.inj h)
    · refine ⟨1, 1, fun j => ?_⟩
      simp only [refill, layout, field, List.length_append, List.length_replicate, one_mul, pow_one]
      omega
    · refine ⟨1, 1, fun j t ht => ?_⟩
      simp only [refill, layout, field, List.length_append, List.length_replicate, one_mul, pow_one]
      omega
  simpa only [refill,Nat.sub_zero,Nat.sub_self] using h

end Register

namespace Register

open PEqualBQP.UniformLanguages CleanBind CleanLoop

variable {ι : Type}

private theorem duplicate (i : ℕ) (xs : ι → List ℕ) (hx : ∀ j, (xs j).length = i)
    (m : ι → ℕ) (r : ι → Word) :
    PolyClean (fun j => layout ((xs j).flatMap field) 0 0 (m j) (r j))
      (fun j => layout ((xs j).flatMap field) (m j) (m j) 0 (r j)) := by
  let guard (j : ι) (t : ℕ) := (field (m j-t) ++ r j).headD false
  have h : PolyClean
      (fun j => drain ((xs j).flatMap field) (r j) (m j) 0)
      (fun j => drain ((xs j).flatMap field) (r j) (m j) (m j)) := by
    refine poly_guarded (fun j => drain ((xs j).flatMap field) (r j) (m j)) m guard
      ?_ ?_ ?_ ?_ (drain_body i xs hx m r) ?_
    · intro j t ht
      have hp := positive_field (m j - t) (by omega) (r j)
      unfold guard
      revert hp
      cases (field (m j - t) ++ r j) <;> simp
    · intro j
      simp only [guard, Nat.sub_self]
      rfl
    · refine ⟨1, 1, fun j => ?_⟩
      simp only [drain, layout, field, List.length_append, List.length_replicate, one_mul, pow_one]
      omega
    · refine ⟨2, 1, fun j t ht => ?_⟩
      simp only [drain, layout, field, List.length_append, List.length_replicate, pow_one]
      omega
    · simpa only [drain, layout, guard, List.flatMap_cons, List.append_assoc] using
        CleanBranch.peek (i+2) (fun e : Reach m => e.val.2 :: e.val.2 :: xs e.val.1)
          (fun e => field (m e.val.1 - e.val.2) ++ r e.val.1)
          (by intro e; simp [hx])
  simpa only [drain, Nat.sub_zero, Nat.sub_self] using h

-- The first loop splits the chosen counter into two scratch registers.
-- The second restores it from the leftmost register and leaves the copy in place.
private theorem copy (i : ℕ) (xs : ι → List ℕ) (hx : ∀ j, (xs j).length = i)
    (m : ι → ℕ) (r : ι → Word) :
    PolyClean (fun j => (xs j).flatMap field ++ (field (m j) ++ r j))
      (fun j => field (m j) ++ ((xs j).flatMap field ++ (field (m j) ++ r j))) := by
  let x (j : ι) := (xs j).flatMap field ++ (field (m j) ++ r j)
  have setup : PolyClean x (fun j => layout ((xs j).flatMap field) 0 0 (m j) (r j)) :=
    compose_clean (insert_after 0 (fun _ => []) (fun _ => rfl) false x)
      (insert_after 0 (fun _ => []) (fun _ => rfl) false (fun j => false :: x j))
  have finish := CleanBranch.remove_flag (fun _ => false) (fun j => field (m j) ++ x j)
  exact compose_clean setup (compose_clean (duplicate i xs hx m r)
    (compose_clean (restore i xs hx m r) finish))

end Register



namespace CounterLang
open PEqualBQP.UniformLanguages CleanBind

variable {ι : Type}

private def enc (v : Env) (w : Word) : Word := v.flatMap field ++ w

private structure Frame (v r : ι → Env) (d : ℕ) : Prop where
  size : ∀ i, (r i).length = d
  lookup : ∀ j, ∃ k : ℕ, ∀ i, read j (v i) = read k (r i)
  width : ∀ i, ((v i).flatMap field).length ≤ ((r i).flatMap field).length

private def Eval (f : Env → ℕ) : Prop :=
  ∀ {ι : Type} {v r : ι → Env} {d : ℕ}, Frame v r d → ∀ w : ι → Word,
    PolyClean (fun i => enc (r i) (w i))
      (fun i => field (f (v i)) ++ enc (r i) (w i))

private def Writes (g : Env → Word) : Prop :=
  ∀ {ι : Type} {v r : ι → Env} {d : ℕ}, Frame v r d → ∀ w : ι → Word,
    PolyClean (fun i => enc (r i) (w i))
      (fun i => enc (r i) (g (v i) ++ w i))

private theorem Frame.pre {v r : ι → Env} {d} (h : Frame v r d) (m : ι → ℕ) :
    Frame v (fun i => m i :: r i) (d+1) := by
  refine ⟨fun i => by simp [h.size],fun j => ?_,fun i => ?_⟩
  · obtain ⟨k,hk⟩ := h.lookup j
    exact ⟨k+1,hk⟩
  · simp only [List.flatMap_cons,List.length_append]
    exact (h.width i).trans (Nat.le_add_left _ _)

private theorem Frame.extend {v r : ι → Env} {d} (h : Frame v r d) (m : ι → ℕ) :
    Frame (fun i => m i :: v i) (fun i => m i :: r i) (d+1) := by
  refine ⟨(h.pre m).size,fun j => ?_,fun i => ?_⟩
  · cases j with
    | zero => exact ⟨0,fun i => rfl⟩
    | succ j => exact (h.pre m).lookup j
  · simp only [List.flatMap_cons,List.length_append]
    exact Nat.add_le_add_left (h.width i) _

private theorem Frame.pull {v r : ι → Env} {d} (h : Frame v r d) {J : Type} (p : J → ι) :
    Frame (v ∘ p) (r ∘ p) d := by
  refine ⟨fun j => h.size (p j),fun i => ?_,fun j => h.width (p j)⟩
  obtain ⟨k,hk⟩ := h.lookup i
  exact ⟨k,fun j => hk (p j)⟩

end CounterLang
namespace CounterLang
open PEqualBQP.UniformLanguages CleanBind CleanLoop

variable {ι : Type}

private theorem markLen (m : ℕ) : (field m).length = m+1 := by simp [field]

private theorem pushConst (n : ℕ) (w : ι → Word) :
    PolyClean w (fun i => field n ++ w i) := by
  simpa only [List.append_nil] using ComposedGenerators.clean_wrap w (field n) []

private theorem shiftDown (n : ι → ℕ) (w : ι → Word) :
    PolyClean (fun i => field (n i) ++ w i) (fun i => field (n i - 1) ++ w i) :=
  Register.decrement 0 (fun _ => []) (fun _ => rfl) n w

private theorem countdown (k : ι → ℕ) (r : ι → ℕ → Word)
    (width : ∃ b q : ℕ, ∀ i, ∀ j < k i, (r i j).length ≤ b*(k i+(r i 0).length+1)^q)
    (step : PolyClean (fun e : Edge k => field (k e.val.1 - e.val.2) ++ r e.val.1 e.val.2)
        (fun e => field (k e.val.1 - e.val.2) ++ r e.val.1 (e.val.2+1))) :
    PolyClean (fun i => field (k i) ++ r i 0) (fun i => r i (k i)) := by
  let x := fun i j => field (k i - j) ++ r i j
  have run : PolyClean (fun i => x i 0) (fun i => x i (k i)) := by
    apply poly_of_bounded_words x k
    · intro i j hj
      have e : k i - j = (k i - (j+1))+1 := by omega
      simp [x,e,field,List.replicate_succ]
    · intro i
      simp [x,field]
    · refine ⟨1,1,fun i => ?_⟩
      simp only [x,List.length_append,markLen,pow_one,one_mul]
      omega
    · obtain ⟨b,q,h⟩ := width
      refine ⟨b+1,max q 1,fun i j hj => ?_⟩
      simp only [x,List.length_append,markLen,Nat.sub_zero]
      have pos : 1 ≤ k i+1+(r i 0).length+1 := by omega
      have h1 := Nat.mul_le_mul_left b
        (Nat.pow_le_pow_left (show k i+(r i 0).length+1 ≤ k i+1+(r i 0).length+1 by omega) q)
      have h2 := Nat.mul_le_mul_left b (Nat.pow_le_pow_right pos (le_max_left q 1))
      have h3 := Nat.pow_le_pow_right pos (le_max_right q 1)
      rw [pow_one] at h3
      rw [Nat.add_mul,one_mul]
      have h4 := h i j hj
      omega
    · simpa only [x,Nat.sub_sub] using (compose_clean step
        (shiftDown (fun e : Edge k => k e.val.1 - e.val.2)
          (fun e => r e.val.1 (e.val.2+1))))
  simp only [x,Nat.sub_self,Nat.sub_zero] at run
  exact compose_clean run (Register.delete_after 0 (fun _ => []) (fun _ => rfl)
    (fun _ => false) (fun i => r i (k i)))

private theorem ignoreStep (x : ι → Word) : PolyClean x x := by
  simpa using ComposedGenerators.clean_wrap x [] []

private theorem wipe (k : ι → ℕ) (x : ι → Word) : PolyClean (fun i => field (k i) ++ x i) x := by
  apply countdown k (fun i _ => x i)
  · exact ⟨1,1,fun i j _ => by rw [pow_one,one_mul];omega⟩
  · exact ignoreStep _

end CounterLang

namespace CounterLang
open PEqualBQP.UniformLanguages CleanBind CleanLoop
variable {ι : Type}

private theorem evalVar (j : ℕ) : Eval (read j) := by
  intro ι v r d h w
  obtain ⟨k,hk⟩ := h.lookup j
  simp only [hk]
  by_cases p : k < d
  · have lt (i : ι) : k < (r i).length := by rw [h.size]; exact p
    have len (i : ι) : ((r i).take k).length = k := by
      rw [List.length_take,min_eq_left (lt i).le]
    have e (i : ι) : enc (r i) (w i) =
        ((r i).take k).flatMap field ++
          (field (read k (r i)) ++ enc ((r i).drop (k+1)) (w i)) := by
      have e' := List.take_append_drop k (r i)
      rw [List.drop_eq_getElem_cons (lt i)] at e'
      have E := congrArg (fun t => enc t (w i)) e'.symm
      simpa only [enc,List.flatMap_append,List.flatMap_cons,List.append_assoc,read,
        List.getElem?_eq_getElem (lt i),Option.getD_some] using E
    simp only [e]
    exact Register.copy k (fun i => (r i).take k) len (fun i => read k (r i))
      (fun i => enc ((r i).drop (k+1)) (w i))
  · have e (i : ι) : read k (r i) = 0 := by
      have l : (r i).length ≤ k := by rw [h.size];omega
      simp [read,List.getElem?_eq_none l]
    simp only [e]
    exact pushConst 0 _

private theorem sumPair (a b : ι → ℕ) (w : ι → Word) :
    PolyClean (fun i => field (b i) ++ (field (a i) ++ w i))
      (fun i => field (a i+b i) ++ w i) := by
  apply countdown b (fun i j => field (a i + j) ++ w i)
  · refine ⟨1,1,fun i j hj => ?_⟩
    simp only [List.length_append,markLen,pow_one,one_mul]
    omega
  · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Nat.add_assoc] using
      Register.increment 1 (fun e : Edge b => [b e.val.1 - e.val.2]) (fun _ => rfl)
        (fun e => a e.val.1 + e.val.2) (fun e => w e.val.1)

private theorem diffPair (a b : ι → ℕ) (w : ι → Word) :
    PolyClean (fun i => field (b i) ++ (field (a i) ++ w i))
      (fun i => field (a i-b i) ++ w i) := by
  apply countdown b (fun i j => field (a i - j) ++ w i)
  · refine ⟨1,1,fun i j _ => ?_⟩
    simp only [List.length_append,markLen,pow_one,one_mul]
    omega
  · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Nat.sub_sub] using
      Register.decrement 1 (fun e : Edge b => [b e.val.1 - e.val.2]) (fun _ => rfl)
        (fun e => a e.val.1 - e.val.2) (fun e => w e.val.1)

private theorem Eval.bin {f g} (h : Eval f) (q : Eval g) (op : ℕ → ℕ → ℕ)
    (two : ∀ {J : Type} (a b : J → ℕ) (w : J → Word),
      PolyClean (fun i => field (b i) ++ (field (a i) ++ w i))
        (fun i => field (op (a i) (b i)) ++ w i)) :
    Eval (fun v => op (f v) (g v)) := by
  intro ι v r d t w
  let a := fun i => f (v i)
  let b := fun i => g (v i)
  have hq := q (t.pre a) w
  simp only [enc,List.flatMap_cons,List.append_assoc] at hq
  exact compose_clean (compose_clean (h t w) hq) (two a b (fun i => enc (r i) (w i)))

private theorem fieldHead (n : ℕ) (x : Word) : (field n ++ x).head? = some true ↔ 0 < n := by
  cases n with
  | zero => simp [field]
  | succ n => simp [field,List.replicate_succ]

private theorem Eval.branch {a b f g} (ha : Eval a) (hb : Eval b) (hf : Eval f) (hg : Eval g) :
    Eval (fun v => if a v < b v then f v else g v) := by
  intro ι v r d t w
  let m := fun i => b (v i) - a (v i)
  let x := fun i => enc (r i) (w i)
  let z := fun i => field (m i) ++ x i
  have first : PolyClean x z := (Eval.bin hb ha Nat.sub diffPair) t w
  refine compose_clean first (CleanBranch.by_head z _ ?_ ?_)
  · let J := {i // (z i).head? = some true}
    have he (i : J) : a (v i.val) < b (v i.val) := Nat.sub_pos_iff_lt.mp
      ((fieldHead (m i.val) (x i.val)).mp i.property)
    simp only [he,ite_true]
    exact compose_clean (wipe (fun i : J => m i.val) (fun i => x i.val))
      (hf (t.pull (fun i : J => i.val)) (fun i => w i.val))
  · let J := {i // (z i).head? ≠ some true}
    have he (i : J) : ¬ a (v i.val) < b (v i.val) := fun hl => i.property
      ((fieldHead (m i.val) (x i.val)).mpr (Nat.sub_pos_of_lt hl))
    simp only [he,ite_false]
    exact compose_clean (wipe (fun i : J => m i.val) (fun i => x i.val))
      (hg (t.pull (fun i : J => i.val)) (fun i => w i.val))

end CounterLang

namespace CounterLang
open PEqualBQP.UniformLanguages CleanBind CleanLoop

variable {ι : Type}

/-- Add the multiplicand to the accumulator without changing either live counter. -/
private theorem accumulate (a t z : ι → ℕ) (w : ι → Word) :
    PolyClean (fun i => field (t i) ++ (field (a i) ++ (field (z i) ++ w i)))
      (fun i => field (t i) ++ (field (a i) ++ (field (z i + a i) ++ w i))) := by
  let r := fun i j => field (t i) ++ (field (a i) ++ (field (z i + j) ++ w i))
  have duplicate : PolyClean (fun i => r i 0) (fun i => field (a i) ++ r i 0) := by
    simpa only [r, Nat.add_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
      Register.copy 1 (fun i => [t i]) (fun _ => rfl) a (fun i => field (z i) ++ w i)
  refine compose_clean duplicate (countdown a r ?_ ?_)
  · refine ⟨1, 1, fun i j hj => ?_⟩
    simp only [r, List.length_append, markLen, pow_one, one_mul]
    omega
  · simpa only [r, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
      Nat.add_assoc] using
      Register.increment 3 (fun e : Edge a =>
        [a e.val.1 - e.val.2, t e.val.1, a e.val.1]) (fun _ => rfl)
        (fun e => z e.val.1 + e.val.2) (fun e => w e.val.1)

/-- Multiply the first two unary fields. The remaining word is arbitrary. -/
private theorem product (a b : ι → ℕ) (w : ι → Word) :
    PolyClean (fun i => field (b i) ++ (field (a i) ++ w i))
      (fun i => field (a i * b i) ++ w i) := by
  let r := fun i j => field (a i) ++ (field (a i * j) ++ w i)
  have setup : PolyClean (fun i => field (b i) ++ (field (a i) ++ w i))
      (fun i => field (b i) ++ r i 0) := by
    simpa only [r, Nat.mul_zero, show field 0 = [false] from rfl, List.cons_append, List.nil_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc] using
      Register.insert_after 2 (fun i => [b i, a i]) (fun _ => rfl) false w
  refine compose_clean setup (compose_clean (countdown b r ?_ ?_)
    (wipe a (fun i => field (a i * b i) ++ w i)))
  · refine ⟨2, 2, fun i j hj => ?_⟩
    simp only [r, List.length_append, markLen, Nat.mul_zero]
    let N := b i + (a i + 1 + (0 + 1 + (w i).length)) + 1
    have bound : a i * j ≤ N ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by unfold N; omega) (by unfold N; omega)
    have linear : N ≤ N ^ 2 := Nat.le_self_pow (by decide) _
    unfold N at bound linear
    omega
  · simpa only [r, Nat.mul_succ] using
      accumulate (fun e : Edge b => a e.val.1) (fun e => b e.val.1 - e.val.2)
        (fun e => a e.val.1 * e.val.2) (fun e => w e.val.1)

end CounterLang
namespace CounterLang
open PEqualBQP.UniformLanguages CleanBind CleanLoop

private theorem enc_cons (m : ℕ) (r : Env) (w : Word) :
    enc (m::r) w = field m ++ enc r w := by
  simp only [enc, List.flatMap_cons, List.append_assoc]

-- The counter goes in front of the register frame. Prepend the zero terminator
-- after that frame, then add a one there in each iteration.
private theorem write_field {f : Env → ℕ} (ev : Eval f) : Writes (fun v => field (f v)) := by
  intro ι v r d h w
  let k := fun i => f (v i)
  let x := fun i (j : ℕ) => enc (r i) (field j ++ w i)
  have zero : PolyClean (fun i => field (k i) ++ enc (r i) (w i))
      (fun i => field (k i) ++ x i 0) := by
    have e := Register.insert_after (d+1) (fun i => k i :: r i)
      (fun i => by simp [h.size]) false w
    simpa only [x, enc, List.flatMap_cons, List.append_assoc,
      show field 0 = [false] from rfl, List.singleton_append] using e
  have width : ∃ b q : ℕ, ∀ i, ∀ j < k i,
      (x i j).length ≤ b*(k i+(x i 0).length+1)^q := by
    refine ⟨1,1,fun i j hj => ?_⟩
    simp only [x, enc, List.length_append, markLen, pow_one, one_mul]
    omega
  have step : PolyClean
      (fun e : Edge k => field (k e.val.1 - e.val.2) ++ x e.val.1 e.val.2)
      (fun e => field (k e.val.1 - e.val.2) ++ x e.val.1 (e.val.2+1)) := by
    have inc := Register.increment (d+1)
      (fun e : Edge k => (k e.val.1 - e.val.2) :: r e.val.1)
      (fun e => by simp [h.size]) (fun e => e.val.2) (fun e => w e.val.1)
    simpa only [x, enc, List.flatMap_cons, List.append_assoc] using inc
  exact compose_clean (ev h w) (compose_clean zero (countdown k x width step))
private theorem Print.writes {g} (hg : Print g) (numbers : ∀ f, Num f → Eval f) : Writes g := by
  induction hg with
  | fieldOf hf => exact write_field (numbers _ hf)
  | nil =>
    intro ι v r d h w
    exact ignoreStep _
  | @append f g _ _ left right =>
    intro ι v r d h w
    simpa only [List.append_assoc] using
      compose_clean (right h w) (left h (fun i => g (v i) ++ w i))
end CounterLang




namespace CounterLang
open PEqualBQP.UniformLanguages CleanBind

private theorem evaluate (f : Env → ℕ) (hf : Num f) : Eval f := by
  induction hf with
  | const n => intro ι v r d h w; exact pushConst n _
  | var j => exact evalVar j
  | add _ _ a b => exact a.bin b Nat.add sumPair
  | sub _ _ a b => exact a.bin b Nat.sub diffPair
  | mul _ _ a b => exact a.bin b Nat.mul product
  | cond _ _ _ _ a b c d => exact a.branch b c d

end CounterLang

namespace Gap
open PEqualBQP.UniformLanguages Turing CleanBind
private def gap (u : Word) (m : ℕ) (w : Word) : List (Option Bool) :=
  u.map some ++ List.replicate m none ++ w.map some
private def Run {s : ℕ} (M : Machine s) (a b : List (Option Bool)) (t : ℕ) : Prop :=
  ∃ (k : ℕ) (z : CleanBind.Cfg s), k ≤ t ∧ (CleanBind.tick M)^[k] (some (TM0.init a)) = some z ∧
    TM0.step M z = none ∧ z.Tape = Tape.mk₁ b
end Gap



namespace Gap
open PEqualBQP.UniformLanguages CleanBind CleanLoop
variable {ι : Type}

private theorem append_flag (b : ι → Bool) (x : ι → Word) (f : Bool → Word) :
    PolyClean (fun i => b i :: x i) (fun i => x i ++ f (b i)) := by
  refine CleanBranch.by_head _ _ ?_ ?_
  · let J := {i // (b i :: x i).head? = some true}
    have hb (e : J) : b e.val = true := Option.some.inj e.property
    simp only [hb]
    exact compose_clean (CleanBranch.remove_flag (fun _ => true) (fun e : J => x e.val))
      (ComposedGenerators.clean_wrap _ [] (f true))
  · let J := {i // (b i :: x i).head? ≠ some true}
    have hb (e : J) : b e.val = false := Bool.eq_false_iff.mpr fun he =>
      e.property (congrArg some he)
    simp only [hb]
    exact compose_clean (CleanBranch.remove_flag (fun _ => false) (fun e : J => x e.val))
      (ComposedGenerators.clean_wrap _ [] (f false))

private theorem walk_step (k : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = k)
    (b : ι → Bool) (r : ι → Word) (f : Bool → Word) :
    PolyClean (fun i => (l i).flatMap field ++ b i :: r i)
      (fun i => (l i).flatMap field ++ (r i ++ f (b i))) := by
  have hp := CleanBranch.peek k l (fun i => b i :: r i) hl
  have ha := append_flag b (fun i => (l i).flatMap field ++ b i :: r i) f
  simp only [List.append_assoc,List.cons_append] at ha
  exact compose_clean hp (compose_clean ha
    (Register.delete_after k l hl b (fun i => r i ++ f (b i))))

private theorem walk (k : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = k)
    (x w : ι → Word) (f : Bool → Word) :
    PolyClean (fun i => field (x i).length ++ ((l i).flatMap field ++ (x i ++ w i)))
      (fun i => (l i).flatMap field ++ (w i ++ (x i).flatMap f)) := by
  let n (i : ι) := (x i).length
  let tape (i : ι) (j : ℕ) :=
    (l i).flatMap field ++ ((x i).drop j ++ (w i ++ ((x i).take j).flatMap f))
  have width : ∃ b q : ℕ, ∀ i, ∀ j < n i, (tape i j).length ≤ b*(n i+(tape i 0).length+1)^q := by
    let B := (f true).length + (f false).length
    have bound (s : Word) : (s.flatMap f).length ≤ B*s.length := by
      induction s with
      | nil => simp
      | cons b s ih =>
        rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
        have : (f b).length ≤ B := by cases b <;> unfold B <;> omega
        omega
    refine ⟨B+1,1,fun i j hj => ?_⟩
    have hb := (bound ((x i).take j)).trans
      (Nat.mul_le_mul_left B (show ((x i).take j).length ≤ n i+(tape i 0).length+1 by
        rw [List.length_take]; omega))
    rw [pow_one,Nat.add_mul,one_mul]
    simp only [tape,n,List.drop_zero,List.take_zero,List.flatMap_nil,List.append_nil,
      List.length_append,List.length_drop] at hb ⊢
    omega
  have step : PolyClean (fun e : Edge n => field (n e.val.1 - e.val.2) ++ tape e.val.1 e.val.2)
      (fun e => field (n e.val.1 - e.val.2) ++ tape e.val.1 (e.val.2+1)) := by
    let bit (e : Edge n) := (x e.val.1)[e.val.2]'e.property
    have hd (e : Edge n) : (x e.val.1).drop e.val.2 =
        bit e :: (x e.val.1).drop (e.val.2+1) :=
      List.drop_eq_getElem_cons e.property
    have ht (e : Edge n) : (x e.val.1).take (e.val.2+1) =
        (x e.val.1).take e.val.2 ++ [bit e] :=
      List.take_succ_eq_append_getElem e.property
    have h := walk_step (k+1)
      (fun e : Edge n => (n e.val.1 - e.val.2) :: l e.val.1)
      (fun e => by simp [hl]) bit
      (fun e => (x e.val.1).drop (e.val.2+1) ++
        (w e.val.1 ++ ((x e.val.1).take e.val.2).flatMap f)) f
    simpa only [tape,hd,ht,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.append_assoc,List.cons_append] using h
  simpa only [tape,n,List.drop_zero,List.take_zero,List.flatMap_nil,List.append_nil,
    List.drop_length,List.take_length,List.nil_append] using CounterLang.countdown n tape width step

end Gap




namespace Gap
open PEqualBQP.UniformLanguages CleanBind CounterLang
variable {ι : Type}

private theorem wipe_regs (d : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = d) (w : ι → Word) :
    PolyClean (fun i => enc (l i) (w i)) w := by
  induction d generalizing l with
  | zero =>
    have he (i : ι) : l i = [] := List.length_eq_zero_iff.mp (hl i)
    simp only [he,enc,List.flatMap_nil,List.nil_append]
    exact ignoreStep w
  | succ d ih =>
    have he (i : ι) : enc (l i) (w i) =
        field ((l i).headD 0) ++ enc (l i).tail (w i) := by
      have hs := hl i
      cases h : l i with
      | nil => simp [h] at hs
      | cons a r => simp [enc]
    simp only [he]
    exact compose_clean (wipe (fun i => (l i).headD 0) (fun i => enc (l i).tail (w i)))
      (ih (fun i => (l i).tail) (fun i => by simp [hl]))

private theorem print_regs (fs : List (Env → ℕ)) (h : ∀ f ∈ fs, Num f) :
    Print (fun v => (fs.map (fun f => f v)).flatMap field) := by
  induction fs with
  | nil => exact Print.nil
  | cons f fs ih =>
    exact (Print.fieldOf (h f List.mem_cons_self)).append
      (ih (fun g hg => h g (List.mem_cons_of_mem _ hg)))

private theorem regs (d : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = d) (w : ι → Word)
    (fs : List (Env → ℕ)) (h : ∀ f ∈ fs, Num f) :
    PolyClean (fun i => enc (l i) (w i))
      (fun i => enc (fs.map (fun f => f (l i))) (w i)) := by
  have frame : Frame l l d := ⟨hl,fun j => ⟨j,fun _ => rfl⟩,fun _ => le_rfl⟩
  have hw := wipe_regs d l hl (fun i => enc (fs.map (fun f : Env → ℕ => f (l i))) (w i))
  exact compose_clean ((print_regs fs h).writes evaluate frame w) hw

end Gap




namespace Gap.Head
open PEqualBQP.UniformLanguages Turing
open Register (chain)

private abbrev State := Fin 15
private abbrev Config := TM0.Cfg (Option Bool) State
private abbrev Strip := List (Option Bool)

private def tag (b : Bool) (q₀ q₁ : State) : State := if b then q₁ else q₀

-- State 5 reads the first unprocessed bit. A single blank
-- separates it from the unary length and the processed prefix.
private def M : Machine 14 := fun q a =>
  match q.val with
  | 0 => some (1, .move .left)
  | 1 => some (2, .move .left)
  | 2 => some (3, .write (some false))
  | 3 => some (4, .move .right)
  | 4 => some (5, .move .right)
  | 5 =>
    match a with
    | none => some (12, .move .left)
    | some b => some (tag b 6 7, .write none)
  | 6 => some (8, .move .left)
  | 7 => some (9, .move .left)
  | 8 => some (10, .write (some false))
  | 9 => some (10, .write (some true))
  | 10 => if a.isSome then some (10, .move .left) else some (11, .write (some true))
  | 11 => if a.isSome then some (11, .move .right) else some (5, .move .right)
  | 12 => some (13, .move .left)
  | 13 => if a.isSome then some (13, .move .left) else some (14, .move .right)
  | _ => none

private def B (w : Word) : Strip := w.map some

private theorem bytes_append (u v : Word) : B (u ++ v) = B u ++ B v :=
  List.map_append

private theorem bytes_cons (b : Bool) (u : Word) : B (b::u) = some b :: B u := rfl

private def right (l r : Strip) : Tape (Option Bool) := Tape.mk₂ l r

private def left (l r : Strip) : Tape (Option Bool) :=
  ⟨(ListBlank.mk l).head, (ListBlank.mk l).tail, ListBlank.mk r⟩

private theorem turn_left (l r : Strip) : (right l r).move .left = left l r := by
  simp only [right, left, Tape.mk₂, Tape.move, Tape.mk', ListBlank.cons_head_tail]

private theorem turn_right (l r : Strip) : (left l r).move .right = right l r := by
  rw [← turn_left, Tape.move_left_right]

private def R (q : State) (l r : Strip) : Config := ⟨q, right l r⟩
private def L (q : State) (l r : Strip) : Config := ⟨q, left l r⟩
private abbrev run := Register.run M

private theorem trim (q : State) (l r : Strip) (n : ℕ) :
    R q l (r ++ List.replicate n none) = R q l r := by
  have h : ListBlank.mk r = ListBlank.mk (r ++ List.replicate n none) :=
    Quotient.sound (show BlankRel r (r ++ List.replicate n none) from Or.inl ⟨n,rfl⟩)
  unfold R right Tape.mk₂
  rw [← h]

private theorem moveL {q q' : State} (l r : Strip)
    (h : M q (right l r).head = some (q', .move .left)) :
    run (R q l r) (L q' l r) 1 := by
  change (M q (right l r).head).map _ = _
  rw [h]
  change some (⟨q',(right l r).move .left⟩ : Config) = _
  rw [turn_left]
  rfl

private theorem moveR {q q' : State} (l r : Strip)
    (h : M q (left l r).head = some (q', .move .right)) :
    run (L q l r) (R q' l r) 1 := by
  change (M q (left l r).head).map _ = _
  rw [h]
  change some (⟨q',(left l r).move .right⟩ : Config) = _
  rw [turn_right]
  rfl

private theorem scanL (q : State) (u : Word) (l r : Strip)
    (h : ∀ b : Bool, M q (some b) = some (q, .move .left)) :
    run (L q (B u ++ l) r) (L q l (B u.reverse ++ r)) u.length := by
  induction u generalizing r with
  | nil => rfl
  | cons b u ih =>
    have hs : run (L q (B (b::u) ++ l) r) (L q (B u ++ l) (some b::r)) 1 := by
      change (M q (some b)).map _ = _
      rw [h]
      rfl
    simpa only [List.reverse_cons, bytes_append, List.append_assoc, List.length_cons,
      Nat.one_add, show B [b] = [some b] from rfl, List.singleton_append]
      using chain hs (ih (some b::r))

private theorem scanR (q : State) (u : Word) (l r : Strip)
    (h : ∀ b : Bool, M q (some b) = some (q, .move .right)) :
    run (R q l (B u ++ r)) (R q (B u.reverse ++ l) r) u.length := by
  induction u generalizing l with
  | nil => rfl
  | cons b u ih =>
    have hs : run (R q l (B (b::u) ++ r)) (R q (some b::l) (B u ++ r)) 1 := by
      change (M q (some b)).map _ = _
      rw [h]
      rfl
    simpa only [List.reverse_cons, bytes_append, List.append_assoc, List.length_cons,
      Nat.one_add, show B [b] = [some b] from rfl, List.singleton_append]
      using chain hs (ih (some b::l))

private def prefixWord (p : Word) := field p.length ++ p
private def stage (p r : Word) : Config :=
  R 5 (none :: B (prefixWord p).reverse) (B r)

private theorem begin_run (x : Word) : run (R 0 [] (B x)) (stage [] x) 5 := by
  have h0 : run (R 0 [] (B x)) (L 1 [] (B x)) 1 := moveL _ _ rfl
  have h1 : run (L 1 [] (B x)) (R 5 [none, some false] (B x)) 4 := rfl
  exact chain h0 h1

private theorem grow_left (u : Word) (b : Bool) (tail : Strip) :
    run (R 5 (none :: B u.reverse) (some b :: tail))
      (R 5 (none :: B (true :: (u ++ [b])).reverse) tail)
      (2 * u.length + 8) := by
  have h0 : run (R 5 (none :: B u.reverse) (some b :: tail))
      (L 10 (B (u ++ [b]).reverse) (none::tail)) 3 := by
    rw [List.reverse_append, bytes_append]
    cases b <;> rfl
  have h1 := scanL 10 (u ++ [b]).reverse [] (none::tail)
    (fun _ => rfl)
  rw [List.append_nil, List.reverse_reverse, List.length_reverse] at h1
  have h2 : run (L 10 [] (B (u ++ [b]) ++ none :: tail))
      (R 11 [] (B (true :: (u ++ [b])) ++ none :: tail)) 1 := rfl
  have h3 := scanR 11 (true :: (u ++ [b])) [] (none::tail)
    (fun _ => rfl)
  rw [List.append_nil] at h3
  have h4 : run (R 11 (B (true :: (u ++ [b])).reverse) (none::tail))
      (R 5 (none :: B (true :: (u ++ [b])).reverse) tail) 1 := rfl
  rw [show 2*u.length+8 = 3+(u++[b]).reverse.length+1+(true::(u++[b])).length+1 by
    simp only [List.length_reverse, List.length_append, List.length_cons, List.length_nil]; omega,
    List.length_reverse]
  exact chain (chain (chain (chain h0 h1) h2) h3) h4

private theorem prefix_snoc (p : Word) (b : Bool) :
    prefixWord (p ++ [b]) = true :: (prefixWord p ++ [b]) := by
  simp only [prefixWord, field, List.length_append, List.length_cons, List.length_nil,
    List.replicate_succ, List.cons_append, List.append_assoc]

private theorem prefix_len (p : Word) : (prefixWord p).length = 2*p.length + 1 := by
  simp only [prefixWord, field, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

private theorem rounds (p r : Word) :
    run (stage p r) (stage (p ++ r) [])
      (4*p.length*r.length + 2*r.length^2 + 8*r.length) := by
  induction r generalizing p with
  | nil => rw [List.append_nil]; rfl
  | cons b r ih =>
    have f := grow_left (prefixWord p) b (B r)
    rw [← prefix_snoc, prefix_len] at f
    have h := chain f (ih (p++[b]))
    rw [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at h
    rw [List.length_cons, show 4*p.length*(r.length+1) + 2*(r.length+1)^2 + 8*(r.length+1) =
      2*(2*p.length+1)+8 + (4*(p.length+1)*r.length + 2*r.length^2 + 8*r.length) by ring]
    exact h

private theorem rewind (u : Word) :
    run (R 5 (none :: B u.reverse) []) (R 14 [] (B u)) (u.length+3) := by
  have h0 : run (R 5 (none :: B u.reverse) []) (L 12 (none :: B u.reverse) []) 1 :=
    moveL _ _ rfl
  have h1 : run (L 12 (none :: B u.reverse) []) (L 13 (B u.reverse) [none]) 1 := rfl
  have h2 := scanL 13 u.reverse [] [none] (fun _ => rfl)
  rw [List.append_nil, List.reverse_reverse, List.length_reverse] at h2
  have h3 : run (L 13 [] (B u ++ [none])) (R 14 [] (B u ++ [none])) 1 := moveR _ _ rfl
  rw [← trim 14 [] (B u) 1, show u.length+3 = 1+1+u.length+1 by omega]
  exact chain (chain (chain h0 h1) h2) h3

private theorem clean (x : Word) : CleanBind.Clean M x (field x.length ++ x) (9*(x.length+1)^2) := by
  have h := rounds [] x
  rw [List.nil_append, List.length_nil] at h
  have g := chain (chain (begin_run x) h) (rewind (prefixWord x))
  refine ⟨_,_,?_,g,rfl,rfl⟩
  rw [prefix_len]
  nlinarith [Nat.zero_le x.length]

private theorem mark {ι : Type} (x : ι → Word) :
    CleanBind.PolyClean x (fun i => field (x i).length ++ x i) :=
  ⟨14,M,9,2,fun i => clean (x i)⟩

end Gap.Head




namespace Gap.Wires
open PEqualBQP PEqualBQP.UniformLanguages CleanBind CleanLoop

variable {w : ℕ}

private def bits (s : Bits w) : Word := List.ofFn (fun i => decide (s i = 1))

@[local simp] private theorem length (s : Bits w) : (bits s).length = w := List.length_ofFn

private theorem bits_length (s : Bits w) : (bits s).length = w := length s

private theorem get (s : Bits w) (i : Fin w) :
    (bits s)[i.val]?.getD false = decide (s i = 1) := by
  rw [List.getElem?_eq_getElem (show i.val < (bits s).length by rw [length]; exact i.isLt)]
  simp only [bits,List.getElem_ofFn,Option.getD_some]

private theorem bits_initial (x : Word) (a : ℕ) :
    bits (initial x a) = x ++ List.replicate a false := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [bits,List.getElem_ofFn]
  by_cases h : i < x.length
  · rw [List.getElem_append_left h]
    simp [initial,h]
  · rw [List.getElem_append_right (Nat.le_of_not_gt h),List.getElem_replicate]
    simp [initial,h]

private theorem bits_write (s : Bits w) (g : Nand w) :
    bits (g.write s) = (bits s).set g.dst.val
      (!(((bits s)[g.a.val]?.getD false) && ((bits s)[g.b.val]?.getD false))) := by
  rw [get,get]
  apply List.ext_getElem (by simp)
  intro j hj hk
  rw [List.getElem_set]
  by_cases h : g.dst.val = j
  · subst j
    simp only [bits,List.getElem_ofFn,Nand.write,Fin.eta,Function.update_self,ite_true,Nand.value]
    exact (by decide : ∀ a b : Fin 2,
      decide (1 - a*b = 1) = !(decide (a = 1) && decide (b = 1))) _ _
  · simp only [ite_eq_right h,bits,List.getElem_ofFn,Nand.write]
    exact congrArg (fun a : Fin 2 => decide (a = 1))
      (Function.update_of_ne (fun e => h (congrArg Fin.val e.symm)) (g.value s) s)

private def tape (out : Fin w) (gs : List (Nand w)) (s : Bits w) : Word :=
  field gs.length ++ (field w ++ (field out.val ++ (gs.flatMap Nand.code ++ bits s)))

private theorem remaining (gs : List (Nand w)) (t : ℕ) :
    ((gs.drop t).flatMap Nand.code).length ≤ (gs.flatMap Nand.code).length := by
  have e := congrArg (fun l : List (Nand w) => (l.flatMap Nand.code).length)
    (List.take_append_drop t gs)
  simp only [List.flatMap_append,List.length_append] at e
  omega

/-- A single machine for one gate, independent of width and program length,
suffices for the entire left fold. The tape never grows between iterations. -/
private theorem iterate {ι : Type} (w : ι → ℕ) (out : ∀ i, Fin (w i))
    (gs : ∀ i, List (Nand (w i))) (s : ∀ i, Bits (w i))
    (step : ∀ {J : Type} (v : J → ℕ) (o : ∀ j, Fin (v j)) (g : ∀ j, Nand (v j))
      (r : ∀ j, List (Nand (v j))) (b : ∀ j, Bits (v j)),
      PolyClean (fun j => tape (o j) (g j :: r j) (b j))
        (fun j => tape (o j) (r j) ((g j).write (b j)))) :
    PolyClean (fun i => tape (out i) (gs i) (s i))
      (fun i => tape (out i) [] (runNand (gs i) (s i))) := by
  let k := fun i => (gs i).length
  let x := fun i t => tape (out i) ((gs i).drop t) (runNand ((gs i).take t) (s i))
  suffices h : PolyClean (fun i => x i 0) (fun i => x i (k i)) by
    simpa only [x,k,List.drop_zero,List.take_zero,List.drop_length,List.take_length,
      runNand,List.foldl_nil] using h
  apply poly_of_bounded_words x k
  · intro i j hj
    have he : ((gs i).drop j).length = (k i - (j+1)) + 1 := by
      rw [List.length_drop]
      change k i - j = _
      omega
    simp only [x,tape,field,he,List.replicate_succ]
    rfl
  · intro i
    simp [x,k,tape,field]
  · refine ⟨1,1,fun i => ?_⟩
    simp only [x,k,tape,List.drop_zero,List.length_append,CounterLang.markLen,one_mul,pow_one]
    omega
  · refine ⟨1,1,fun i j _ => ?_⟩
    have h := remaining (gs i) j
    simp only [x,tape,List.drop_zero,List.length_append,CounterLang.markLen,one_mul,pow_one,
      List.length_drop,length]
    omega
  · let v := fun e : Edge k => w e.val.1
    let o := fun e : Edge k => out e.val.1
    let g := fun e : Edge k => (gs e.val.1)[e.val.2]'e.property
    let r := fun e : Edge k => (gs e.val.1).drop (e.val.2+1)
    let b := fun e : Edge k => runNand ((gs e.val.1).take e.val.2) (s e.val.1)
    have h₀ (e : Edge k) : x e.val.1 e.val.2 = tape (o e) (g e :: r e) (b e) := by
      unfold x
      rw [List.drop_eq_getElem_cons (show e.val.2 < (gs e.val.1).length from e.property)]
    have h₁ (e : Edge k) : x e.val.1 (e.val.2+1) =
        tape (o e) (r e) ((g e).write (b e)) := by
      unfold x
      rw [List.take_succ_eq_append_getElem (show e.val.2 < (gs e.val.1).length from e.property),
        runNand,List.foldl_append]
      rfl
    simp only [h₁,h₀]
    exact step v o g r b

end Gap.Wires








namespace Gap.Access
open PEqualBQP.UniformLanguages CleanBind CounterLang
variable {ι : Type}

private def span : ℕ → Env → ℕ
  | 0, _ => 0
  | d+1, v => CounterLang.read 0 v + 1 + span d v.tail

private theorem span_num (d : ℕ) : Num (span d) := by
  induction d with
  | zero => exact Num.const 0
  | succ d ih => exact ((Num.var 0).add (.const 1)).add ih.lift

private theorem span_length (l : Env) : span l.length l = (l.flatMap field).length := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    simp only [List.length_cons,span,List.tail_cons,List.flatMap_cons,List.length_append,
      markLen,ih]
    rfl

private def keep (d : ℕ) := (List.range d).map (fun j => CounterLang.read (j+1))

private theorem keep_tail (l : Env) (n : ℕ) :
    (keep l.length).map (fun f => f (n::l)) = l := by
  apply List.ext_getElem
  · simp [keep]
  · intro k hk hk'
    simp only [keep,List.getElem_map,List.getElem_range]
    change (l[k]?).getD 0 = _
    rw [List.getElem?_eq_getElem hk']
    rfl

private theorem rotate (d : ℕ) (l : ι → Env) (hl : ∀ i, (l i).length = d)
    (u v : ι → Word) :
    PolyClean (fun i => field (u i).length ++ enc (l i) (u i ++ v i))
      (fun i => enc (l i) (v i ++ u i)) := by
  have single (w : Word) : w.flatMap (fun b => [b]) = w := by
    induction w <;> simp_all
  simpa only [single,enc] using walk d l hl u v (fun b => [b])

-- Subtract the register block and suffix lengths from the full tape length.
-- This gives exactly the number of leading data bits to rotate out of the way.
private theorem seek (d : ℕ) (l : ι → Env) (hl : ∀ i, (l i).length = d)
    (u v : ι → Word) :
    PolyClean (fun i => field (v i).length ++ enc (l i) (u i ++ v i))
      (fun i => field (v i).length ++ enc (l i) (v i ++ u i)) := by
  let r := fun i => (v i).length :: l i
  have hr (i : ι) : (r i).length = d+1 := by simp [r,hl]
  let w := fun i => u i ++ v i
  let x := fun i => enc (r i) (w i)
  let z := fun i => (x i).length :: r i
  let f := fun p : Env => CounterLang.read 0 p - span (d+1) p.tail - CounterLang.read 1 p
  have hf : Num f := ((Num.var 0).sub (span_num (d+1)).lift).sub (.var 1)
  have hf' (i : ι) : f (z i) = (u i).length := by
    change (x i).length - span (d+1) (r i) - (v i).length = _
    rw [← hr i,span_length]
    simp only [x,enc,w,List.length_append]
    omega
  have hk (i : ι) : (keep (d+1)).map (fun g => g (z i)) = r i := by
    rw [← hr i]
    exact keep_tail _ _
  have transform := regs (d+2) z (fun i => by simp [z,hr]) w (f :: keep (d+1)) (by
    intro g hg
    rcases List.mem_cons.mp hg with h | h
    · exact h.symm ▸ hf
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact Num.var _)
  simp only [List.map_cons,hf',hk,enc,List.flatMap_cons,List.append_assoc] at transform
  have a : PolyClean x (fun i => field (u i).length ++ x i) := by
    refine compose_clean (Head.mark x) ?_
    simpa only [z,x,enc,List.flatMap_cons,List.append_assoc] using transform
  simpa only [x,w,r,enc,List.flatMap_cons,List.append_assoc] using
    compose_clean a (rotate (d+1) r hr u v)

private theorem save (b : ι → Bool) (x y : ι → Word) (h : PolyClean x y) :
    PolyClean (fun i => b i :: x i) (fun i => field (b i).toNat ++ y i) := by
  obtain ⟨s,M,c,k,run⟩ := h
  have branch {J : Type} (j : J → ι) (a : Bool) (ha : ∀ i, b (j i) = a) :
      PolyClean (fun i => b (j i) :: x (j i)) (fun i => field (b (j i)).toNat ++ y (j i)) := by
    simp only [ha]
    exact compose_clean (CleanBranch.remove_flag (fun _ => a) (fun i => x (j i)))
      (compose_clean ⟨s,M,c,k,fun i => run (j i)⟩ (pushConst a.toNat (fun i => y (j i))))
  refine CleanBranch.by_head _ _ ?_ ?_
  · exact branch Subtype.val true (fun i => Option.some.inj i.property)
  · exact branch Subtype.val false (fun i => Bool.eq_false_iff.mpr fun e =>
      i.property (congrArg some e))

private theorem fetch (d : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = d)
    (u v : ι → Word) (b : ι → Bool) :
    PolyClean (fun i => field ((v i).length+1) ++ enc (l i) (u i ++ b i :: v i))
      (fun i => field (b i).toNat ++ enc (l i) (u i ++ b i :: v i)) := by
  let t := fun i => b i :: v i
  let r := fun i => (t i).length :: l i
  have hr (i : ι) : (r i).length = d+1 := by simp [r,hl]
  have peek := CleanBranch.peek (d+1) r (fun i => t i ++ u i) hr
  simp only [r,List.flatMap_cons,List.append_assoc] at peek
  exact compose_clean (seek d l hl u t)
    (compose_clean peek (save b _ _ (rotate d l hl t u)))

private theorem store (d : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = d)
    (u v : ι → Word) (b : ι → Bool) (c : Bool) :
    PolyClean (fun i => field ((v i).length+1) ++ enc (l i) (u i ++ b i :: v i))
      (fun i => enc (l i) (u i ++ c :: v i)) := by
  let r := fun i => ((v i).length+1) :: l i
  have hr (i : ι) : (r i).length = d+1 := by simp [r,hl]
  let rest := fun i => v i ++ u i
  have replace := compose_clean (Register.delete_after (d+1) r hr b rest)
    (Register.insert_after (d+1) r hr c rest)
  simp only [r,List.flatMap_cons,List.append_assoc] at replace
  exact compose_clean (seek d l hl u (fun i => b i :: v i))
    (compose_clean replace (rotate d l hl (fun i => c :: v i) u))

end Gap.Access






namespace Gap.BitIO
open PEqualBQP PEqualBQP.UniformLanguages CleanBind CounterLang
variable {ι : Type} {n : ℕ}

private def left (u : Word) (s : Bits n) (a : Fin n) := u ++ (Wires.bits s).take a.val
private def right (s : Bits n) (a : Fin n) := (Wires.bits s).drop (a.val+1)
private def bit (s : Bits n) (a : Fin n) := (Wires.bits s)[a.val]?.getD false

private theorem distance (s : Bits n) (a : Fin n) :
    (right s a).length + 1 = n - a.val := by
  rw [right,List.length_drop,Wires.length]
  omega

private theorem split_bit (u : Word) (s : Bits n) (a : Fin n) :
    left u s a ++ bit s a :: right s a = u ++ Wires.bits s := by
  have h : a.val < (Wires.bits s).length := by rw [Wires.length]; exact a.isLt
  rw [left,bit,right,List.append_assoc,List.getElem?_eq_getElem h,Option.getD_some,
    ← List.drop_eq_getElem_cons h,List.take_append_drop]

private theorem set_bit (u : Word) (s : Bits n) (a : Fin n) (c : Bool) :
    left u s a ++ c :: right s a = u ++ (Wires.bits s).set a.val c := by
  have h : a.val < (Wires.bits s).length := by rw [Wires.length]; exact a.isLt
  rw [left,right,List.append_assoc,List.set_eq_take_append_cons_drop,ite_eq_left h]

private theorem fetch (d : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = d)
    (w : ι → ℕ) (s : ∀ i, Bits (w i)) (a : ∀ i, Fin (w i)) (u : ι → Word) :
    PolyClean (fun i => field (w i - (a i).val) ++ enc (l i) (u i ++ Wires.bits (s i)))
      (fun i => field ((Wires.bits (s i))[(a i).val]?.getD false).toNat ++
        enc (l i) (u i ++ Wires.bits (s i))) := by
  have h := Access.fetch d l hl (fun i => left (u i) (s i) (a i))
    (fun i => right (s i) (a i)) (fun i => bit (s i) (a i))
  simp only [distance,split_bit] at h
  exact h

private theorem store (d : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = d)
    (w : ι → ℕ) (s : ∀ i, Bits (w i)) (a : ∀ i, Fin (w i)) (u : ι → Word) (c : Bool) :
    PolyClean (fun i => field (w i - (a i).val) ++ enc (l i) (u i ++ Wires.bits (s i)))
      (fun i => enc (l i) (u i ++ (Wires.bits (s i)).set (a i).val c)) := by
  have h := Access.store d l hl
    (fun i => left (u i) (s i) (a i)) (fun i => right (s i) (a i))
    (fun i => bit (s i) (a i)) c
  simp only [distance,split_bit] at h
  simpa only [set_bit] using h

private theorem put (d : ℕ) (l : ι → List ℕ) (hl : ∀ i, (l i).length = d)
    (w : ι → ℕ) (s : ∀ i, Bits (w i)) (a : ∀ i, Fin (w i)) (u : ι → Word) (c : ι → Bool) :
    PolyClean (fun i => field (c i).toNat ++
        (field (w i - (a i).val) ++ enc (l i) (u i ++ Wires.bits (s i))))
      (fun i => enc (l i) (u i ++ (Wires.bits (s i)).set (a i).val (c i))) := by
  let x := fun i => field (w i - (a i).val) ++ enc (l i) (u i ++ Wires.bits (s i))
  have branch {J : Type} (j : J → ι) (b : Bool) (h : ∀ i, c (j i) = b) :
      PolyClean (fun i => field (c (j i)).toNat ++ x (j i))
        (fun i => enc (l (j i)) (u (j i) ++ (Wires.bits (s (j i))).set (a (j i)).val (c (j i)))) := by
    simp only [h]
    exact compose_clean (wipe (fun _ => b.toNat) (fun i => x (j i)))
      (store d (l ∘ j) (fun i => hl (j i)) (w ∘ j) (fun i => s (j i))
        (fun i => a (j i)) (u ∘ j) b)
  have flag (i : ι) : (field (c i).toNat ++ x i).head? = some true ↔ c i = true := by
    rw [fieldHead]
    cases c i <;> decide
  refine CleanBranch.by_head (fun i => field (c i).toNat ++ x i) _ ?_ ?_
  · exact branch Subtype.val true (fun i => (flag i.val).mp i.property)
  · exact branch Subtype.val false (fun i => Bool.eq_false_iff.mpr (mt (flag i.val).mpr i.property))

end Gap.BitIO








namespace Gap.Wires
open PEqualBQP PEqualBQP.UniformLanguages CleanBind CleanLoop CounterLang

variable {ι : Type}

/-- Keep the length register while moving its payload to the end. -/
private theorem moveInput (x w : ι → Word) :
    PolyClean (fun i => field (x i).length ++ x i ++ w i)
      (fun i => field (x i).length ++ (w i ++ x i)) := by
  have h := Register.copy 0 (fun _ => []) (fun _ => rfl)
    (fun i => (x i).length) (fun i => x i ++ w i)
  have g := Gap.walk 1 (fun i => [(x i).length]) (fun _ => rfl) x w (fun b => [b])
  simp only [List.flatMap_nil,List.nil_append,List.flatMap_singleton,List.flatMap_singleton'] at h g
  simpa only [List.append_assoc] using compose_clean h g

/-- Convert the unary count into that many zero-valued work wires. -/
private theorem zeros (a : ι → ℕ) (w : ι → Word) :
    PolyClean (fun i => field (a i) ++ w i) (fun i => w i ++ List.replicate (a i) false) := by
  let z := fun i t => w i ++ List.replicate t false
  suffices h : PolyClean (fun i => field (a i) ++ z i 0) (fun i => z i (a i)) by
    simpa only [z,List.replicate_zero,List.append_nil] using h
  apply countdown a z
  · refine ⟨1,1,fun i j hj => ?_⟩
    simp only [z,List.length_append,List.length_replicate,one_mul,pow_one]
    omega
  · simpa only [z,List.nil_append,List.replicate_succ',List.append_assoc] using
      ComposedGenerators.clean_wrap
        (fun e : Edge a => field (a e.val.1 - e.val.2) ++ z e.val.1 e.val.2) [] [false]

private theorem setup (x : ι → Word) (C : ∀ i, Program Nand (x i).length) :
    PolyClean (fun i => field (x i).length ++ x i ++ (C i).code Nand.code)
      (fun i => tape (C i).output (C i).gates (initial (x i) (C i).ancillas)) := by
  let a := fun i => (C i).ancillas
  let o := fun i => (C i).output.val
  let k := fun i => (C i).gates.length
  let n := fun i => (x i).length
  let w := fun i => (C i).gates.flatMap Nand.code ++ x i
  have h := Gap.regs 4 (fun i => [n i,a i,o i,k i]) (fun _ => rfl) w
    [read 1,read 3,fun v => read 0 v + read 1 v,read 2] (by
      intro f hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact .var 1
      · exact .var 3
      · exact (Num.var 0).add (.var 1)
      · exact .var 2)
  have h' : PolyClean (fun i => field (n i) ++ ((C i).code Nand.code ++ x i))
      (fun i => field (a i) ++ (field (k i) ++
        (field (n i + a i) ++ (field (o i) ++ w i)))) := by
    simpa [enc,Program.code,List.append_assoc,CounterLang.read,a,o,k,n,w] using h
  have g := zeros a (fun i => field (k i) ++ (field (n i + a i) ++ (field (o i) ++ w i)))
  simpa only [tape,bits_initial,List.append_assoc,a,o,k,n,w] using
    compose_clean (moveInput x (fun i => (C i).code Nand.code)) (compose_clean h' g)

end Gap.Wires






namespace Gap.Wires
open PEqualBQP PEqualBQP.UniformLanguages CleanBind CounterLang
variable {ι : Type}

private theorem select_bit (x y : ι → Word) (b : ι → Bool) :
    PolyClean (fun i => field (x i).length ++ (field (y i).length ++ (x i ++ b i :: y i)))
      (fun i => [b i]) := by
  have empty (u : Word) : u.flatMap (fun _ => ([] : Word)) = [] := by
    induction u with
    | nil => rfl
    | cons _ _ ih => exact ih
  let l (i : ι) := [(y i).length]
  have h₀ := walk 1 l (fun _ => rfl) x (fun i => b i :: y i) (fun _ => [])
  have h₁ := walk_step 1 l (fun _ => rfl) b y (fun z => [z])
  have h₂ := walk 0 (fun _ => []) (fun _ => rfl) y (fun i => [b i]) (fun _ => [])
  simp only [l,empty,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nil_append] at h₀ h₁ h₂
  exact compose_clean (compose_clean h₀ h₁) h₂

private theorem readout (w : ι → ℕ) (out : ∀ i, Fin (w i)) (s : ∀ i, Bits (w i)) :
    PolyClean (fun i => tape (out i) [] (s i)) (fun i => [decide (s i (out i) = 1)]) := by
  let x (i : ι) := (bits (s i)).take (out i).val
  let y (i : ι) := (bits (s i)).drop ((out i).val + 1)
  let b (i : ι) := decide (s i (out i) = 1)
  have ht (i : ι) : (out i).val < (bits (s i)).length := by rw [length]; exact (out i).isLt
  have hx (i : ι) : (x i).length = (out i).val := by
    unfold x
    rw [List.length_take,min_eq_left (ht i).le]
  have hy (i : ι) : (y i).length = w i - (out i).val - 1 := by
    simp only [y,List.length_drop,length,Nat.sub_sub]
  have hs (i : ι) : x i ++ b i :: y i = bits (s i) := by
    have hb := get (s i) (out i)
    rw [List.getElem?_eq_getElem (ht i),Option.getD_some] at hb
    have h := List.take_append_drop (out i).val (bits (s i))
    rw [List.drop_eq_getElem_cons (ht i),hb] at h
    exact h
  have setup : PolyClean (fun i => tape (out i) [] (s i))
      (fun i => field (out i).val ++ (field (w i - (out i).val - 1) ++ bits (s i))) := by
    have h := regs 3 (fun i => [0,w i,(out i).val]) (fun _ => rfl) (fun i => bits (s i))
      [read 2,fun v => read 1 v - read 2 v - 1] (by
        intro f hf
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
        rcases hf with rfl | rfl
        · exact .var 2
        · exact ((Num.var 1).sub (.var 2)).sub (.const 1))
    simpa only [tape,enc,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
      List.length_nil,List.append_nil,List.nil_append,List.append_assoc] using! h
  have pick := select_bit x y b
  simp only [hx,hy,hs] at pick
  exact compose_clean setup pick

end Gap.Wires




namespace Gap.Wires
open PEqualBQP PEqualBQP.UniformLanguages CleanBind CounterLang

private theorem nandNat (a b : Bool) : 1 - b.toNat*a.toNat = (!(a && b)).toNat := by
  cases a <;> cases b <;> rfl

private theorem step {ι : Type} (w : ι → ℕ) (o : ∀ i, Fin (w i)) (g : ∀ i, Nand (w i))
    (r : ∀ i, List (Nand (w i))) (s : ∀ i, Bits (w i)) :
    PolyClean (fun i => tape (o i) (g i :: r i) (s i))
      (fun i => tape (o i) (r i) ((g i).write (s i))) := by
  let a := fun i => (g i).a
  let b := fun i => (g i).b
  let d := fun i => (g i).dst
  let u := fun i => (r i).flatMap Nand.code
  let v := fun i => u i ++ bits (s i)
  let k := fun i => (r i).length
  let x := fun i => (bits (s i))[(a i).val]?.getD false
  let y := fun i => (bits (s i))[(b i).val]?.getD false
  let e := fun i => w i - (d i).val
  let t := fun i => w i - (b i).val
  let z := fun i => [k i,w i,(o i).val]
  let l := fun i => [k i+1,w i,(o i).val,0,(a i).val,(b i).val,(d i).val]
  have init := regs 7 l (fun _ => rfl) v
    [fun j => read 1 j-read 4 j,fun j => read 1 j-read 5 j,
     fun j => read 1 j-read 6 j,fun j => read 0 j-1,read 1,read 2] (by
      simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
      exact ⟨.sub (.var 1) (.var 4),.sub (.var 1) (.var 5),.sub (.var 1) (.var 6),
        .sub (.var 0) (.const 1),.var 1,.var 2⟩)
  have first := BitIO.fetch 5 (fun i => t i :: e i :: z i) (fun _ => rfl) w s a u
  have sw := regs 6 (fun i => (x i).toNat :: t i :: e i :: z i) (fun _ => rfl) v
    [read 1,read 0,read 2,read 3,read 4,read 5] (by
      simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
      exact ⟨.var 1,.var 0,.var 2,.var 3,.var 4,.var 5⟩)
  have second := BitIO.fetch 5 (fun i => (x i).toNat :: e i :: z i) (fun _ => rfl) w s b u
  have gate := regs 6 (fun i => (y i).toNat :: (x i).toNat :: e i :: z i)
    (fun _ => rfl) v [fun j => 1-read 0 j*read 1 j,read 2,read 3,read 4,read 5] (by
      simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
      exact ⟨.sub (.const 1) (.mul (.var 0) (.var 1)),.var 2,.var 3,.var 4,.var 5⟩)
  change PolyClean _ (fun i => enc ((1-(y i).toNat*(x i).toNat)::e i::z i) (v i)) at gate
  simp only [nandNat] at gate
  have put := BitIO.put 3 z (fun _ => rfl) w s d u (fun i => !(x i && y i))
  change PolyClean _ (fun i => enc ((w i - (a i).val) :: t i :: e i :: z i) (v i)) at init
  change PolyClean _ (fun i => enc (t i :: (x i).toNat :: e i :: z i) (v i)) at sw
  simp only [enc,List.flatMap_cons,List.append_assoc] at init first sw second gate put
  have run := compose_clean (compose_clean (compose_clean (compose_clean
    (compose_clean init first) sw) second) gate) put
  simp only [tape,Nand.code,List.flatMap_cons,List.length_cons,bits_write,List.append_assoc]
  simpa only [l,enc,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,z]
    using run
end Gap.Wires





namespace Gap.Wires
open PEqualBQP PEqualBQP.UniformLanguages CleanBind

private theorem eval {ι : Type} (x : ι → Word) (C : ∀ i, Program Nand (x i).length) :
    PolyTransduces (fun i => field (x i).length ++ x i ++ (C i).code Nand.code)
      (fun i => [decide (runNand (C i).gates (initial (x i) (C i).ancillas) (C i).output = 1)]) := by
  let w := fun i => (x i).length + (C i).ancillas
  let out := fun i => (C i).output
  let g := fun i => (C i).gates
  let s := fun i => initial (x i) (C i).ancillas
  have loop := iterate w out g s step
  have last := readout w out (fun i => runNand (g i) (s i))
  obtain ⟨n,M,a,p,run⟩ := compose_clean (setup x C) (compose_clean loop last)
  exact ⟨n,M,a,p,fun i => forget (run i)⟩
end Gap.Wires




private theorem eval_thm :
    ∀ (x1 : Type) (x2 : x1 → PEqualBQP.UniformLanguages.Word) (x3 : (x3 : x1) → PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.Nand (List.length (x2 x3))), PEqualBQP.UniformLanguages.PolyTransduces (fun (x4 : x1) => PEqualBQP.UniformLanguages.field (List.length (x2 x4)) ++ x2 x4 ++ (x3 x4).code fun {x5 : ℕ} => PEqualBQP.UniformLanguages.Nand.code) fun (x4 : x1) => [Decidable.decide (PEqualBQP.UniformLanguages.runNand (x3 x4).gates (PEqualBQP.UniformLanguages.initial (x2 x4) (x3 x4).ancillas) (x3 x4).output = (1 : Fin (2 : ℕ)))] := by
  intro ι x C
  exact Gap.Wires.eval x C
end EvalMod

namespace CompMod

namespace CleanBounds

open PEqualBQP.UniformLanguages Turing

private abbrev Cfg (s : ℕ) := TM0.Cfg (Option Bool) (Fin (s + 1))
private abbrev tick {s : ℕ} (M : Machine s) (v : Option (Cfg s)) := v.bind (TM0.step M)

private def clearFrom (T : Tape (Option Bool)) (n : ℕ) : Prop :=
  ∀ i : ℕ, n ≤ i → T.nth (i : ℤ) = none

private theorem advance {s : ℕ} (M : Machine s) (u v : Cfg s) (n : ℕ)
    (h : TM0.step M u = some v) (hc : clearFrom u.Tape n) :
    clearFrom v.Tape (n + 1) := by
  simp only [TM0.step, Option.map_eq_some_iff] at h
  rcases h with ⟨⟨r, act⟩, hm, rfl⟩
  intro i hi
  cases act with
  | write a =>
    change (u.Tape.write a).nth (i : ℤ) = none
    rw [Tape.write_nth, ite_eq_right (by omega)]
    exact hc i (by omega)
  | move d =>
    change (u.Tape.move d).nth (i : ℤ) = none
    cases d with
    | left =>
      rw [Tape.move_left_nth, show (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) by omega]
      exact hc _ (by omega)
    | right =>
      rw [Tape.move_right_nth, show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by omega]
      exact hc _ (by omega)

private theorem blank_region {s : ℕ} (M : Machine s) (w : Word) (k : ℕ) (z : Cfg s)
    (h : (tick M)^[k] (some (TM0.init (w.map some))) = some z) :
    clearFrom z.Tape (w.length + k) := by
  induction k generalizing z with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst z
    intro i hi
    change (Tape.mk' (ListBlank.mk []) (ListBlank.mk (w.map some))).nth (i : ℤ) = none
    rw [Tape.mk'_nth_nat, ListBlank.nth_mk]
    exact List.getI_eq_default _ (by simpa using hi)
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h
    cases ht : (tick M)^[k] (some (TM0.init (w.map some))) with
    | none =>
      rw [ht] at h
      change (none : Option (Cfg s)) = some z at h
      cases h
    | some u =>
      rw [ht] at h
      exact advance M u z (w.length + k) h (ih u ht)

private theorem output_bound {s : ℕ} (M : Machine s) (w v : Word) (t : ℕ)
    (h : OutputsWithin M w v t) : v.length ≤ w.length + t := by
  rcases h with ⟨z, ⟨⟨⟨k, he⟩, hle⟩⟩, _, hr⟩
  change k ≤ t at hle
  by_contra! hgt
  have hm : w.length + t < (v.map some).length := by simpa using hgt
  have hb := blank_region M w k z he (w.length + t) (by omega)
  rw [← Tape.right₀_nth, hr, ListBlank.nth_mk, List.getI_eq_getElem _ hm,
      List.getElem_map] at hb
  cases hb

private theorem bump (n c k : ℕ) : n + c * (n + 1)^k + 1 ≤ (c + 1) * (n + 1)^(k+1) := by
  have hp : 1 ≤ (n + 1)^k := Nat.one_le_pow _ _ (by omega)
  have h1 : (n + 1)^k ≤ (n + 1)^(k + 1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h2 : n + 1 ≤ (n + 1)^(k + 1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ hp
  have h3 := Nat.mul_le_mul_left c h1
  rw [Nat.add_mul, one_mul]
  omega

end CleanBounds

namespace CleanBind

open PEqualBQP.UniformLanguages Turing

private abbrev Cfg (s : ℕ) := TM0.Cfg (Option Bool) (Fin (s+1))
private abbrev tick {s : ℕ} (M : Machine s) (v : Option (Cfg s)) := v.bind (TM0.step M)
private def inl {s : ℕ} (r : ℕ) (q : Fin (s+1)) : Fin (s+r+1+1) := ⟨q.val,by omega⟩
private def inr (s : ℕ) {r : ℕ} (q : Fin (r+1)) : Fin (s+r+1+1) := ⟨s+1+q.val,by omega⟩
private def liftCfg {a b : ℕ} (f : Fin (a+1) → Fin (b+1)) (z : Cfg a) : Cfg b := ⟨f z.q,z.Tape⟩

private def join {s r : ℕ} (M : Machine s) (N : Machine r) : Machine (s+r+1) := fun q a =>
  if h : q.val < s+1 then
    match M ⟨q.val,h⟩ a with
    | some (j,u) => some (inl r j,u)
    | none => some (inr s (0 : Fin (r+1)), .write a)
  else (N ⟨q.val - (s+1),by omega⟩ a).map (fun ju => (inr s ju.1,ju.2))

private theorem sim {a b : ℕ} (M : Machine a) (P : Machine b) (f : Fin (a+1) → Fin (b+1))
    (h : ∀ q c j u, M q c = some (j,u) → P (f q) c = some (f j,u))
    (x y : Cfg a) (k : ℕ) (he : (tick M)^[k] (some x) = some y) :
    (tick P)^[k] (some (liftCfg f x)) = some (liftCfg f y) := by
  induction k generalizing y with
  | zero =>
    simp only [Function.iterate_zero_apply,Option.some.injEq] at he ⊢
    rw [he]
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at he ⊢
    cases hw : (tick M)^[k] (some x) with
    | none => rw [hw] at he; change (none : Option (Cfg a)) = some y at he; cases he
    | some z =>
      rw [hw] at he
      rw [ih z hw]
      change TM0.step M z = some y at he
      simp only [TM0.step,Option.map_eq_some_iff] at he
      rcases he with ⟨⟨j,u⟩,hh,rfl⟩
      change (P (f z.q) z.Tape.head).map _ = _
      rw [h _ _ _ _ hh]
      cases u <;> rfl

private theorem left_sim {s r : ℕ} (M : Machine s) (N : Machine r) (q c j u)
    (h : M q c = some (j,u)) : join M N (inl r q) c = some (inl r j,u) := by
  simp [join,inl,q.isLt,h]

private theorem right_step {s r : ℕ} (M : Machine s) (N : Machine r) (q : Fin (r+1)) (c) :
    join M N (inr s q) c = (N q c).map (fun ju => (inr s ju.1,ju.2)) := by
  have ha : ¬ (inr s q).val < s+1 := by simp only [inr]; omega
  simp only [join,dite_eq_right ha]
  have hq : (⟨(inr s q).val - (s+1),by simp only [inr]; omega⟩ : Fin (r+1)) = q := by
    apply Fin.ext
    simp only [inr]
    omega
  rw [hq]

private def Clean {s : ℕ} (M : Machine s) (x y : Word) (t : ℕ) : Prop :=
  ∃ (k : ℕ) (z : Cfg s), k ≤ t ∧ (tick M)^[k] (some (TM0.init (x.map some))) = some z ∧
    TM0.step M z = none ∧ z.Tape = Tape.mk₁ (y.map some)

private theorem transport {s r : ℕ} (M : Machine s) (N : Machine r) (x y : Word) (i j t l : ℕ)
    (h : Clean M x y i) (v : Cfg r) (hl : l ≤ j)
    (hr : (tick N)^[l] (some (TM0.init (y.map some))) = some v)
    (hn : TM0.step N v = none) (ht : j+(i+1) ≤ t) :
    ∃ k, k ≤ t ∧ (tick (join M N))^[k] (some (TM0.init (x.map some))) =
      some (liftCfg (inr s) v) ∧ TM0.step (join M N) (liftCfg (inr s) v) = none := by
  obtain ⟨k,u,hk,he,hh,hy⟩ := h
  have h1 := sim M (join M N) (inl r) (left_sim M N) _ _ _ he
  have h2 : tick (join M N) (some (liftCfg (inl r) u)) =
      some (liftCfg (inr s) (TM0.init (y.map some) : Cfg r)) := by
    have hu : M u.q u.Tape.head = none := by
      simpa only [TM0.step,Option.map_eq_none_iff] using hh
    have hw : join M N (inl r u.q) u.Tape.head =
        some (inr s (0:Fin (r+1)),.write u.Tape.head) := by
      simp [join,inl,u.q.isLt,hu]
    change (join M N (inl r u.q) u.Tape.head).map _ = _
    rw [hw]
    change some (⟨inr s (0:Fin (r+1)),u.Tape.write u.Tape.head⟩ : Cfg (s+r+1)) = _
    rw [Tape.write_self,hy]
    rfl
  have h3 := sim N (join M N) (inr s) (by
    intro q c a d hstep
    rw [right_step, hstep]
    rfl) (TM0.init (y.map some)) v l hr
  have htime : l+(k+1) ≤ t := by omega
  refine ⟨l+(k+1),htime,?_,?_⟩
  · change (tick (join M N))^[l+(k+1)] (some (liftCfg (inl r) (TM0.init (x.map some) : Cfg s))) = _
    rw [Function.iterate_add_apply,Function.iterate_succ_apply' _ k,h1,h2,h3]
  · have hnv : N v.q v.Tape.head = none := by
      simpa only [TM0.step,Option.map_eq_none_iff] using hn
    change (join M N (inr s v.q) v.Tape.head).map _ = none
    rw [right_step,hnv]
    rfl

private theorem bind {s r : ℕ} (M : Machine s) (N : Machine r) (x y z : Word) (i j t : ℕ)
    (h : Clean M x y i) (g : OutputsWithin N y z j) (ht : j+(i+1) ≤ t) :
    OutputsWithin (join M N) x z t := by
  obtain ⟨v,⟨⟨⟨l,hr⟩,hl⟩⟩,hn,hz⟩ := g
  change l ≤ j at hl
  obtain ⟨k,hk,he,hh⟩ := transport M N x y i j t l h v hl hr hn ht
  exact ⟨liftCfg (inr s) v,⟨⟨⟨k,he⟩,hk⟩⟩,hh,hz⟩

private theorem bind_clean {s r : ℕ} (M : Machine s) (N : Machine r) (x y z : Word) (i j t : ℕ)
    (h : Clean M x y i) (g : Clean N y z j) (ht : j+(i+1) ≤ t) :
    Clean (join M N) x z t := by
  obtain ⟨l,v,hl,hr,hn,hz⟩ := g
  obtain ⟨k,hk,he,hh⟩ := transport M N x y i j t l h v hl hr hn ht
  exact ⟨k,liftCfg (inr s) v,hk,he,hh,hz⟩

private def PolyClean {ι : Type} (x y : ι → Word) : Prop :=
  ∃ (s : ℕ) (M : Machine s) (a p : ℕ), ∀ i, Clean M (x i) (y i) (a*((x i).length + 1)^p)

private theorem forget {s : ℕ} {M : Machine s} {x y : Word} {t : ℕ} (h : Clean M x y t) :
    OutputsWithin M x y t := by
  obtain ⟨k,u,hk,he,hh,hy⟩ := h
  refine ⟨u,⟨⟨⟨k,he⟩,hk⟩⟩,hh,?_⟩
  rw [hy]
  exact Tape.mk'_right₀ _ _

private theorem clock {s : ℕ} {M : Machine s} {x y : Word} (a p b q : ℕ)
    (h : Clean M x y (a*(x.length+1)^p)) :
    b*(y.length+1)^q + (a*(x.length+1)^p + 1) ≤
      ((a+1)+b*(a+1)^q)*(x.length+1)^(p+(p+1)*q) := by
  let u := x.length + 1
  have hu : 1 ≤ u := Nat.succ_pos _
  have ha : y.length + 1 ≤ (a+1)*u^(p+1) :=
    le_trans (Nat.succ_le_succ (CleanBounds.output_bound M _ _ _ (forget h)))
      (CleanBounds.bump _ a p)
  have hM : a*u^p + 1 ≤ (a+1) * u^(p + (p+1)*q) := by
    calc
      _ ≤ (a+1)*u^p := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add_left (Nat.one_le_pow _ _ hu) _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (Nat.le_add_right _ _))
  have hN : b*(y.length+1)^q ≤ (b*(a+1)^q) * u^(p + (p+1)*q) := by
    calc
      _ ≤ b*((a+1)*u^(p+1))^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
      _ = (b*(a+1)^q) * u^((p+1)*q) := by rw [mul_pow, pow_mul, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (Nat.le_add_left _ _))
  rw [Nat.add_mul,Nat.add_comm _ (a * _ + 1)]
  exact Nat.add_le_add hM hN

private theorem compose {ι : Type} {x y z : ι → Word} (h : PolyClean x y) (g : PolyTransduces y z) :
    PolyTransduces x z := by
  obtain ⟨s,M,a,p,run⟩ := h
  obtain ⟨r,N,b,q,run'⟩ := g
  refine ⟨s+r+1, join M N, (a+1)+b*(a+1)^q, p+(p+1)*q, fun i => ?_⟩
  exact bind M N _ _ _ _ _ _ (run i) (run' i) (clock a p b q (run i))

private theorem compose_clean {ι : Type} {x y z : ι → Word} (h : PolyClean x y) (g : PolyClean y z) :
    PolyClean x z := by
  obtain ⟨s,M,a,p,run⟩ := h
  obtain ⟨r,N,b,q,run'⟩ := g
  refine ⟨s+r+1, join M N, (a+1)+b*(a+1)^q, p+(p+1)*q, fun i => ?_⟩
  exact bind_clean M N _ _ _ _ _ _ (run i) (run' i) (clock a p b q (run i))

end CleanBind
namespace DoubleUnary
open PEqualBQP.UniformLanguages Turing
private def right (l r : Word) : Tape (Option Bool) := Tape.mk₂ (l.map some) (r.map some)
private def left (l r : Word) : Tape (Option Bool) :=
  ⟨(ListBlank.mk (l.map some)).head, (ListBlank.mk (l.map some)).tail, ListBlank.mk (r.map some)⟩

private theorem turn_left (l r : Word) : (right l r).move .left = left l r := by
  simp only [right, left, Tape.mk₂, Tape.move, Tape.mk', ListBlank.cons_head_tail]

private theorem turn_right (l r : Word) : (left l r).move .right = right l r := by
  rw [← turn_left, Tape.move_left_right]

end DoubleUnary


namespace PairCodec

open PEqualBQP.UniformLanguages Turing

private def pack (x : Word) : Word := x.flatMap (fun b => [true,b])

private theorem pack_length (x : Word) : (pack x).length = 2*x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change (true::b::pack x).length = _
    rw [List.length_cons,List.length_cons,List.length_cons,ih]
    omega

namespace Encode

private abbrev State := Fin 14
private abbrev Config := TM0.Cfg (Option Bool) State

-- Save the input bit b while inserting a true symbol at the right of the prefix.
-- c is the symbol carried one position to the left. The erased input cell is a delimiter.
private def home (b : Bool) : State := if b then 4 else 3
private def shift (b c : Bool) : State :=
  if b then (if c then 9 else 8) else (if c then 7 else 6)
private def replace (b c : Bool) : State :=
  if b then (if c then 13 else 12) else (if c then 11 else 10)

private def fill (b c : Bool) (a : Option Bool) : Option (State × TM0.Stmt (Option Bool)) :=
  some (match a with | none => home b | some d => shift b d, .write (some c))

private def seek (b : Bool) (a : Option Bool) : Option (State × TM0.Stmt (Option Bool)) :=
  match a with
  | none => some (5,.write (some b))
  | some _ => some (home b,.move .right)

private def M : Machine 13 := fun q a =>
  match q.val with
  | 0 => match a with
    | none => some (1,.move .left)
    | some b => some (shift b true,.write none)
  | 1 => if a.isSome then some (1,.move .left) else some (2,.move .right)
  | 2 => none
  | 3 => seek false a
  | 4 => seek true a
  | 5 => some (0,.move .right)
  | 6 => some (10,.move .left)
  | 7 => some (11,.move .left)
  | 8 => some (12,.move .left)
  | 9 => some (13,.move .left)
  | 10 => fill false false a
  | 11 => fill false true a
  | 12 => fill true false a
  | _ => fill true true a

private abbrev tick (v : Option Config) := v.bind (TM0.step M)
private def run (x y : Config) (k : ℕ) : Prop := tick^[k] (some x) = some y

private theorem chain {x y z : Config} {i j : ℕ} (h : run x y i) (g : run y z j) :
    run x z (i+j) := by
  unfold run at *
  rw [Nat.add_comm,Function.iterate_add_apply,h,g]

private def pos (q : State) (l : Word) (r : List (Option Bool)) : Config :=
  ⟨q,Tape.mk₂ (l.map some) r⟩

-- Walk left until the first blank, write the last carried bit, then return.
-- The arbitrary suffix may contain a blank and is never read by this subroutine.
private theorem insert (b c : Bool) (l : Word) (a : Option Bool) (r : List (Option Bool)) :
    run (pos (shift b c) l (a::r)) (pos (home b) (c::l) (a::r)) (3*l.length+3) := by
  induction l generalizing c a r with
  | nil =>
    have h0 : run (pos (shift b c) [] (a::r)) (pos (replace b c) [] (none::a::r)) 1 := by
      cases b <;> cases c <;> rfl
    have h1 : run (pos (replace b c) [] (none::a::r)) (pos (home b) [] (some c::a::r)) 1 := by
      cases b <;> cases c <;> rfl
    have ret : run (pos (home b) [] (some c::a::r)) (pos (home b) [c] (a::r)) 1 := by
      cases b <;> rfl
    change run _ _ 3
    exact chain (chain h0 h1) ret
  | cons d l ih =>
    have h : run (pos (shift b c) (d::l) (a::r))
        (pos (shift b d) l (some c::a::r)) 2 := by
      cases b <;> cases c <;> cases d <;> rfl
    have ret : run (pos (home b) (d::l) (some c::a::r))
        (pos (home b) (c::d::l) (a::r)) 1 := by cases b <;> rfl
    rw [List.length_cons, show 3*(l.length+1)+3 = 2+(3*l.length+3)+1 by omega]
    exact chain (chain h (ih d (some c) (a::r))) ret

private def stage (l x : Word) := pos 0 l (x.map some)

private theorem grow (l x : Word) (b : Bool) :
    run (stage l (b::x)) (stage (b::true::l) x) (3*l.length+6) := by
  have h0 : run (stage l (b::x)) (pos (shift b true) l (none::x.map some)) 1 := rfl
  have h1 := insert b true l none (x.map some)
  have h2 : run (pos (home b) (true::l) (none::x.map some))
      (stage (b::true::l) x) 2 := by cases b <;> rfl
  rw [show 3*l.length+6 = 1+(3*l.length+3)+2 by omega]
  exact chain (chain h0 h1) h2

private theorem process (l x : Word) :
    run (stage l x) (stage ((pack x).reverse ++ l) [])
      (3*l.length*x.length+3*x.length^2+3*x.length) := by
  induction x generalizing l with
  | nil => simp only [List.length_nil, Nat.mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Nat.add_zero]; rfl
  | cons b x ih =>
    have eq : (pack (b::x)).reverse ++ l = (pack x).reverse ++ (b::true::l) := by
      change (true::b::pack x).reverse ++ l = _
      simp [List.append_assoc]
    rw [eq,List.length_cons,show
        3*l.length*(x.length+1)+3*(x.length+1)^2+3*(x.length+1) =
        3*l.length+6+(3*(b::true::l).length*x.length+3*x.length^2+3*x.length) by
          simp only [List.length_cons]; ring]
    exact chain (grow l x b) (ih (b::true::l))

private def back (l r : Word) : Config := ⟨1,DoubleUnary.left l r⟩

private theorem rewind (l r : Word) :
    run (back l r) (pos 2 [] ((l.reverse ++ r).map some)) (l.length+1) := by
  induction l generalizing r with
  | nil =>
    change some (⟨2,(DoubleUnary.left [] r).move .right⟩ : Config) = some (pos 2 [] (r.map some))
    rw [DoubleUnary.turn_right]
    rfl
  | cons b l ih =>
    have h : run (back (b::l) r) (back l (b::r)) 1 := rfl
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.one_add] using chain h (ih (b::r))

private theorem exact_run (x : Word) :
    run (TM0.init (x.map some)) (pos 2 [] ((pack x).map some))
      (3*x.length^2+5*x.length+2) := by
  have h0 := process [] x
  simp only [List.append_nil,List.length_nil,Nat.mul_zero,Nat.zero_mul,Nat.zero_add] at h0
  have h1 : run (stage (pack x).reverse []) (back (pack x).reverse []) 1 := by
    change some (⟨1,(DoubleUnary.right (pack x).reverse []).move .left⟩ : Config) = some _
    rw [DoubleUnary.turn_left]
    rfl
  have h2 := rewind (pack x).reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,pack_length] at h2
  rw [show 3*x.length^2+5*x.length+2 = 3*x.length^2+3*x.length+1+(2*x.length+1) by ring]
  exact chain (chain h0 h1) h2

private theorem clean (x : Word) : CleanBind.Clean M x (pack x) (3*(x.length+1)^2) := by
  refine ⟨_,_,?_,exact_run x,rfl,rfl⟩
  rw [show 3*(x.length+1)^2 = 3*x.length^2+5*x.length+2+(x.length+1) by ring]
  exact Nat.le_add_right _ _

end Encode

private theorem encode : CleanBind.PolyClean id (fun x : Word => x.flatMap (fun b => [true,b])) :=
  ⟨13,Encode.M,3,2,Encode.clean⟩

namespace Decode

private abbrev State := Fin 12
private abbrev Config := TM0.Cfg (Option Bool) State
private abbrev Cells := List (Option Bool)

-- Erase the tag of the next pair. Move to the left margin and push the
-- decoded prefix right by one cell, stopping at the erased tag.
private def push (c : Option Bool) : State :=
  match c with
  | none => 3
  | some false => 4
  | some true => 5

private def carry (b : Bool) : State := if b then 7 else 6

private def shift (c a : Option Bool) : Option (State × TM0.Stmt (Option Bool)) :=
  some (match a with | none => 8 | some b => carry b, .write c)

private def M : Machine 11 := fun q a =>
  match q.val with
  | 0 => if a.isSome then some (1,.write none) else some (9,.move .left)
  | 1 => some (2,.move .left)
  | 2 => if a.isSome then some (2,.move .left) else some (3,.move .right)
  | 3 => shift none a
  | 4 => shift (some false) a
  | 5 => shift (some true) a
  | 6 => some (4,.move .right)
  | 7 => some (5,.move .right)
  | 8 => some (11,.move .right)
  | 9 => if a.isSome then some (9,.move .left) else some (10,.move .right)
  | 10 => none
  | _ => some (0,.move .right)

private abbrev tick (v : Option Config) := v.bind (TM0.step M)
private def run (x y : Config) (k : ℕ) : Prop := tick^[k] (some x) = some y

private theorem chain {x y z : Config} {i j : ℕ} (h : run x y i) (g : run y z j) :
    run x z (i+j) := by
  unfold run at *
  rw [Nat.add_comm,Function.iterate_add_apply,h,g]

private def pos (q : State) (l r : Cells) : Config := ⟨q,Tape.mk₂ l r⟩

private def back (q : State) (l : Word) (r : Cells) : Config :=
  ⟨q,⟨(ListBlank.mk (l.map some)).head,(ListBlank.mk (l.map some)).tail,ListBlank.mk r⟩⟩

private theorem enter_left (q v : State) (l : Word) (r : Cells)
    (h : M q (ListBlank.mk r).head = some (v,.move .left)) :
    run (pos q (l.map some) r) (back v l r) 1 := by
  change (M q (ListBlank.mk r).head).map _ = _
  rw [h]
  change some (⟨v,(Tape.mk₂ (l.map some) r).move .left⟩ : Config) = _
  simp only [Tape.mk₂,Tape.move,Tape.mk',ListBlank.cons_head_tail,back]

private theorem scan_left (v w : State) (l : Word) (r : Cells)
    (hs : ∀ b, M v (some b) = some (v,.move .left))
    (he : M v none = some (w,.move .right)) :
    run (back v l r) (pos w [] (l.reverse.map some ++ r)) (l.length+1) := by
  induction l generalizing r with
  | nil =>
    change run (back v [] r) (pos w [] r) 1
    change (M v none).map _ = _
    rw [he]
    change some (⟨w,(back v [] r).Tape.move .right⟩ : Config) = _
    simp only [back,pos,Tape.move,Tape.mk₂,Tape.mk',List.map_nil,ListBlank.cons_head_tail]
  | cons b l ih =>
    have h : run (back v (b::l) r) (back v l (some b::r)) 1 := by
      change (M v (some b)).map _ = _
      rw [hs]
      rfl
    simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.singleton_append,List.length_cons,Nat.one_add] using chain h (ih (some b::r))

private theorem compress (x : Word) (c : Option Bool) (l r : Cells) :
    run (pos (push c) l (x.map some ++ none::r))
      (pos 11 (x.reverse.map some ++ c::l) r) (2*x.length+2) := by
  induction x generalizing c l with
  | nil =>
    cases c with
    | none => rfl
    | some b => cases b <;> rfl
  | cons b x ih =>
    have step : run (pos (push c) l ((b::x).map some ++ none::r))
        (pos (push (some b)) (c::l) (x.map some ++ none::r)) 2 := by
      cases c with
      | none => cases b <;> rfl
      | some d => cases d <;> cases b <;> rfl
    rw [List.length_cons,show 2*(x.length+1)+2 = 2+(2*x.length+2) by omega]
    simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.singleton_append] using chain step (ih (some b) (c::l))

private theorem trim_blank (l : Cells) : ListBlank.mk (l ++ [none]) = ListBlank.mk l := by
  have h : ListBlank.mk ([none] : Cells) = ListBlank.mk [] :=
    ListBlank.cons_head_tail (ListBlank.mk [])
  rw [← ListBlank.append_mk,h,ListBlank.append_mk,List.append_nil]

private def stage (l x : Word) := pos 0 (l.map some) ((pack x).map some)

private theorem shrink (l x : Word) (b : Bool) :
    run (stage l (b::x)) (stage (b::l) x) (3*l.length+6) := by
  let r := some b :: (pack x).map some
  have erase : run (stage l (b::x)) (pos 1 (l.map some) (none::r)) 1 := rfl
  have start := enter_left 1 2 l (none::r) rfl
  have scan := scan_left 2 3 l (none::r) (fun _ => rfl) rfl
  have slide := compress l.reverse none [] r
  rw [List.reverse_reverse,List.length_reverse] at slide
  have he : pos 11 (l.map some ++ [none]) r = pos 11 (l.map some) r := by
    unfold pos Tape.mk₂
    rw [trim_blank]
  rw [he] at slide
  have last : run (pos 11 (l.map some) r) (stage (b::l) x) 1 := rfl
  rw [show 3*l.length+6 = 1+1+(l.length+1)+(2*l.length+2)+1 by omega]
  exact chain (chain (chain (chain erase start) scan) slide) last

private theorem process (l x : Word) :
    ∃ k, 2*k = 6*l.length*x.length+3*x.length^2+9*x.length ∧
      run (stage l x) (stage (x.reverse ++ l) []) k := by
  induction x generalizing l with
  | nil => exact ⟨0,by simp,rfl⟩
  | cons b x ih =>
    obtain ⟨k,hk,h⟩ := ih (b::l)
    refine ⟨3*l.length+6+k,?_,?_⟩
    · rw [List.length_cons] at hk ⊢
      rw [Nat.mul_add 2 _ k,hk]
      ring
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using
        chain (shrink l x b) h

private theorem exact_run (x : Word) :
    ∃ k, 2*k = 3*x.length^2 + 11*x.length + 4 ∧
      run (TM0.init ((pack x).map some)) (pos 10 [] (x.map some)) k := by
  obtain ⟨k,hk,h⟩ := process [] x
  simp only [List.append_nil,List.length_nil,Nat.mul_zero,Nat.zero_mul,Nat.zero_add] at hk h
  have h0 := enter_left 0 9 x.reverse [] rfl
  have h1 := scan_left 9 10 x.reverse [] (fun _ => rfl) rfl
  rw [List.reverse_reverse,List.length_reverse,List.append_nil] at h1
  refine ⟨k+1+(x.length+1),?_,chain (chain h h0) h1⟩
  omega

private theorem clean (x : Word) : CleanBind.Clean M (pack x) x (2*((pack x).length+1)^2) := by
  obtain ⟨k, hk, hr⟩ := exact_run x
  refine ⟨k,_,?_,hr,rfl,rfl⟩
  rw [pack_length,show 2*(2*x.length+1)^2 = 8*x.length^2+8*x.length+2 by ring]
  omega

end Decode

private theorem decode : CleanBind.PolyClean (fun x : Word => x.flatMap (fun b => [true,b])) id :=
  ⟨11,Decode.M,2,2,Decode.clean⟩

private theorem encode_family {ι : Type} (x : ι → Word) :
    CleanBind.PolyClean x (fun i => pack (x i)) :=
  ⟨13,Encode.M,3,2,fun i => Encode.clean (x i)⟩

private theorem decode_family {ι : Type} (x : ι → Word) :
    CleanBind.PolyClean (fun i => pack (x i)) x :=
  ⟨11,Decode.M,2,2,fun i => Decode.clean (x i)⟩

private theorem transfer {ι : Type} {x y : ι → Word}
    (h : CleanBind.PolyClean (fun i => pack (x i)) (fun i => pack (y i))) :
    CleanBind.PolyClean x y :=
  CleanBind.compose_clean (CleanBind.compose_clean (encode_family x) h) (decode_family y)

end PairCodec

namespace PairSim
open Turing PEqualBQP.UniformLanguages
private abbrev A := Option Bool
private abbrev B := ListBlank A
private abbrev Q (s : ℕ) := Fin 17 × Fin (s+1)
private abbrev C (s : ℕ) := TM0.Cfg A (Q s)
variable {s : ℕ}

private def tag (a : A) := a.map (fun _ => true)
private def encode (x : Word) : Word := x.flatMap (fun b => [true,b])
private def renc (r : B) : B := r.flatMap (fun a => [tag a,a]) ⟨2,rfl⟩
private def lenc (l : List A) : B := ListBlank.mk (l.flatMap (fun a => [a,some true]))

private theorem rcons (r : B) (a : A) :
    renc (r.cons a) = ((renc r).cons a).cons (tag a) := by
  rw [renc, ListBlank.cons_flatMap]
  rfl

private theorem rsplit (r : B) :
    renc r = ((renc r.tail).cons r.head).cons (tag r.head) := by
  rw [← rcons, ListBlank.cons_head_tail]

private theorem rword (x : Word) : renc (ListBlank.mk (x.map some)) =
    ListBlank.mk ((encode x).map some) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change renc ((ListBlank.mk (x.map some)).cons (some b)) = _
    rw [rcons,ih]
    rfl

private def machine (M : Machine s) : TM0.Machine A (Q s) := fun ⟨p,q⟩ a =>
  match p.val with
  | 0 => some ((1,q),.move .right)
  | 1 =>
    match M q a with
    | none => some ((8,q),.move .left)
    | some (j,.write b) => some ((1,j),.write b)
    | some (j,.move .left) => some ((if a.isSome then 2 else 3,j),.move .left)
    | some (j,.move .right) => some ((4,j),.move .left)
  | 2 => some ((6,q),.write (some true))
  | 3 => some ((6,q),.write none)
  | 4 => some ((5,q),.write (some true))
  | 5 => some ((7,q),.move .right)
  | 6 => some ((1,q),.move .left)
  | 7 => some ((0,q),.move .right)
  | 8 => some ((9,q),.write (some true))
  | 9 => some ((10,q),.move .left)
  | 10 => some ((11,q),.write none)
  | 11 => some ((12,q),.move .left)
  | 12 => if a.isSome then some ((9,q),.write none) else some ((13,q),.move .right)
  | 13 => if a.isSome then some ((14,q),.move .right) else some ((13,q),.move .right)
  | 14 => some ((if a.isSome then 15 else 16,q),.move .left)
  | 16 => some ((15,q),.write none)
  | _ => none

private def cfg (q : Fin (s+1)) (a : A) (l : List A) (u : A) (r : B) : C s :=
  ⟨(1,q),a,(lenc l).cons u,renc r⟩

private def run (M : Machine s) (x y : C s) (k : ℕ) : Prop :=
  (fun o => Option.bind o (TM0.step (machine M)))^[k] (some x) = some y

variable (M : Machine s) (q j : Fin (s+1)) (a : A) (l : List A) (u : A) (r : B)

private theorem chain {x y z : C s} {k t : ℕ} (h : run M x y k) (g : run M y z t) :
    run M x z (k+t) := by
  unfold run at *
  rw [Nat.add_comm k t, Function.iterate_add_apply, h, g]

private theorem write (b : A) (h : M q a = some (j,.write b)) :
    run M (cfg q a l u r) (cfg j b l u r) 1 := by
  change (machine M (1,q) a).map _ = _
  simp only [machine,h]
  rfl

private theorem right (h : M q a = some (j,.move .right)) :
    run M (cfg q a l u r) (cfg j r.head (a::l) (tag r.head) r.tail) 5 := by
  unfold run cfg
  rw [rsplit r]
  revert r
  intro r
  refine r.induction_on ?_
  intro r
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply, Option.bind_some,
    TM0.step,machine,h,Tape.move,Tape.write]
  rfl

private theorem left (h : M q a = some (j,.move .left)) :
    ∃ b v, ListBlank.mk l = (ListBlank.mk l.tail).cons b ∧
    run M (cfg q a l u r) (cfg j b l.tail v (r.cons a)) 3 := by
  cases l with
  | nil =>
    refine ⟨none,none,?_,?_⟩
    · exact (ListBlank.cons_head_tail (ListBlank.mk ([]:List A))).symm
    have e : (lenc []).cons none = lenc [] := ListBlank.cons_head_tail (ListBlank.mk ([]:List A))
    unfold run cfg
    rw [rcons,List.tail_nil,e]
    cases a <;> simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,
      Option.bind_some,TM0.step,machine,h,Tape.move,Tape.write] <;> rfl
  | cons b l =>
    refine ⟨b,some true,rfl,?_⟩
    unfold run cfg
    rw [rcons]
    cases a <;> simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,
      Option.bind_some,TM0.step,machine,h,Tape.move,Tape.write] <;> rfl

private theorem simulate (x : Word) (k : ℕ) (z : CleanBind.Cfg s)
    (e : (CleanBind.tick M)^[k] (some (TM0.init (x.map some))) = some z) :
    ∃ (d : ℕ) (w : List A) (v : A), d ≤ 5*k+1 ∧ w.length ≤ k ∧
    ListBlank.mk w = z.Tape.left ∧
    run M (TM0.init ((encode x).map some)) (cfg z.q z.Tape.head w v z.Tape.right) d := by
  induction k generalizing z with
  | zero =>
    simp only [Function.iterate_zero_apply,Option.some.injEq] at e
    subst z
    refine ⟨1,[],tag (ListBlank.mk (x.map some)).head,by decide,by decide,rfl,?_⟩
    unfold TM0.init Tape.mk₁ Tape.mk₂
    rw [← rword, rsplit]
    cases x <;> rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at e
    cases ht : (CleanBind.tick M)^[k] (some (TM0.init (x.map some))) with
    | none => rw [ht] at e; change (none : Option (CleanBind.Cfg s)) = some z at e; cases e
    | some y =>
      obtain ⟨d,w,v,hd,hw,hl,hr⟩ := ih y ht
      rw [ht] at e
      change TM0.step M y = some z at e
      simp only [TM0.step,Option.map_eq_some_iff] at e
      rcases e with ⟨⟨j,u⟩,h,rfl⟩
      cases u with
      | write b => exact ⟨d+1,w,v,by omega, by omega,hl,chain M hr (write M _ _ _ _ _ _ b h)⟩
      | move dir =>
        cases dir with
        | right =>
          refine ⟨d+5,y.Tape.head::w,tag y.Tape.right.head,by omega,by simp; omega,?_,
            chain M hr (right M _ _ _ _ _ _ h)⟩
          change (ListBlank.mk w).cons _ = y.Tape.left.cons _
          rw [hl]
        | left =>
          obtain ⟨b,t,he,hs⟩ := left M y.q j y.Tape.head w v y.Tape.right h
          have hb : y.Tape.left.head = b := by rw [← hl,he,ListBlank.head_cons]
          refine ⟨d+3,w.tail,t,by omega,by simp; omega,?_,?_⟩
          · change ListBlank.mk w.tail = y.Tape.left.tail
            rw [← hl,he,ListBlank.tail_cons]
          · change run M _ (cfg j y.Tape.left.head w.tail t (y.Tape.right.cons y.Tape.head)) _
            rw [hb]
            exact chain M hr hs

private def pad : ℕ → B → B
  | 0,b => b
  | n+1,b => (pad n b).cons none

private theorem pad_step (n : ℕ) (b : B) : pad n (b.cons none) = pad (n+1) b := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (ListBlank.cons none) ih

private def atHead (p : Fin 17) (q : Fin (s+1)) (l : B) (r : B) : C s := ⟨(p,q),Tape.mk' l r⟩
private def emp : B := ListBlank.mk []
private theorem clear (b : B) :
    run M (atHead 9 q (lenc l) b) (atHead 13 q emp (pad (2*l.length+1) b)) (4*l.length+4) := by
  induction l generalizing b with
  | nil =>
    have h : emp.cons none = emp := ListBlank.cons_head_tail emp
    obtain ⟨v,d,rfl⟩ := ListBlank.exists_cons b
    refine d.induction_on ?_
    intro w
    change run M _ (atHead 13 q emp ((ListBlank.mk (v::w)).cons none)) 4
    rw [show atHead 13 q emp ((ListBlank.mk (v::w)).cons none) =
        atHead 13 q (emp.cons none) ((ListBlank.mk (v::w)).cons none) by rw [h]]
    unfold run
    rfl
  | cons a l ih =>
    have h : run M (atHead 9 q (lenc (a::l)) b)
        (atHead 9 q (lenc l) ((b.cons none).cons none)) 4 := by
      obtain ⟨v,d,rfl⟩ := ListBlank.exists_cons b
      refine d.induction_on ?_
      intro w
      unfold run
      rfl
    have H := chain M h (ih ((b.cons none).cons none))
    rw [pad_step,pad_step] at H
    rw [List.length_cons, show 2*(l.length+1)+1 = 2*l.length+1+1+1 by omega,
      show 4*(l.length+1)+4 = 4+(4*l.length+4) by omega]
    exact H

private theorem sweep (b : B) (n : ℕ) :
    run M (atHead 13 q emp (pad n b)) (atHead 13 q emp b) n := by
  induction n with
  | zero => unfold run; rfl
  | succ n ih =>
    have one : run M (atHead 13 q emp (pad (n+1) b)) (atHead 13 q emp (pad n b)) 1 := by
      rw [pad]
      generalize pad n b = c
      have e : emp.cons none = emp := ListBlank.cons_head_tail emp
      refine c.induction_on ?_
      intro w
      rw [show atHead 13 q emp (ListBlank.mk w) =
        atHead 13 q (emp.cons none) (ListBlank.mk w) by rw [e]]
      unfold run
      rfl
    rw [show n+1 = 1+n by omega] at *
    exact chain M one ih

private theorem finish (h : M q a = none) :
    ∃ k, k ≤ 6*l.length+11 ∧
      run M (cfg q a l u r) (atHead 15 q emp (renc (r.cons a))) k := by
  let b := ((renc r).cons a).cons (some true)
  have ini : run M (cfg q a l u r) (atHead 9 q (lenc l) b) 2 := by
    unfold run cfg b
    generalize renc r = c
    refine c.induction_on ?_
    intro w
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,Option.bind_some,
      TM0.step,machine,h,Tape.move,Tape.write]
    rfl
  have t := chain M (chain M ini (clear M q l b)) (sweep M q b (2*l.length+1))
  have last : ∃ k, k ≤ 3 ∧ run M (atHead 13 q emp b) (atHead 15 q emp (renc (r.cons a))) k := by
    unfold b run
    rw [rcons]
    generalize renc r = w
    refine w.induction_on ?_
    intro w
    cases a with
    | none => exact ⟨3,by decide,rfl⟩
    | some a => exact ⟨2,by decide,rfl⟩
  obtain ⟨d,hd,hf⟩ := last
  exact ⟨_,by omega,chain M t hf⟩

private def labels (s : ℕ) : Q s ≃ Fin (17*s+16+1) :=
  finProdFinEquiv.trans (finCongr (by omega))

private theorem labels_zero : labels s default = 0 := by
  apply Fin.ext
  change (0 + (s+1)*0 : ℕ) = 0
  simp

private def linear : Machine (17*s+16) := fun i b =>
  (machine M ((labels s).symm i) b).map fun ju => (labels s ju.1, ju.2)

private def relabel (x : C s) : CleanBind.Cfg (17*s+16) := ⟨labels s x.q,x.Tape⟩

private theorem one_tick (z : C s) :
    CleanBind.tick (linear M) (some (relabel z)) = (TM0.step (machine M) z).map relabel := by
  rcases z with ⟨p,T⟩
  simp only [CleanBind.tick,Option.bind_some,relabel,TM0.step,linear,Equiv.symm_apply_apply]
  cases h : machine M p T.head with
  | none => rfl
  | some ju => rcases ju with ⟨j,u⟩; cases u <;> rfl

private theorem run_linear (x y : C s) (k : ℕ) (h : run M x y k) :
    (CleanBind.tick (linear M))^[k] (some (relabel x)) = some (relabel y) := by
  let f := fun o => Option.bind o (TM0.step (machine M))
  have H : ∀ i, (CleanBind.tick (linear M))^[i] (some (relabel x)) =
      (f^[i] (some x)).map relabel := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' f,ih]
      cases e : f^[i] (some x) with
      | none => rfl
      | some z => exact one_tick M z
  rw [H]
  change f^[k] (some x) = some y at h
  rw [h]
  rfl

private theorem cleans (x y : Word) (t : ℕ) (h : OutputsWithin M x y t) :
    CleanBind.Clean (linear M) (encode x) (encode y) (11*t+12) := by
  obtain ⟨z,⟨⟨⟨k,he⟩,hk⟩⟩,hh,hy⟩ := h
  change k ≤ t at hk
  obtain ⟨d,w,v,hd,hw,_,hr⟩ := simulate M x k z he
  have halt : M z.q z.Tape.head = none := by
    simpa only [TM0.step,Option.map_eq_none_iff] using hh
  obtain ⟨j,hj,hf⟩ := finish M _ _ w v z.Tape.right halt
  change z.Tape.right.cons z.Tape.head = ListBlank.mk (y.map some) at hy
  rw [hy,rword] at hf
  have rr := run_linear M _ _ _ (chain M hr hf)
  have init : relabel (TM0.init ((encode x).map some) : C s) =
      TM0.init ((encode x).map some) := by
    unfold relabel TM0.init
    rw [labels_zero]
    rfl
  rw [init] at rr
  refine ⟨d+j,_,by omega,rr,?_,rfl⟩
  change CleanBind.tick (linear M) (some (relabel _)) = none
  rw [one_tick]
  rfl

private theorem encoded_clean {ι : Type} {x y : ι → Word} (h : PolyTransduces x y) :
    CleanBind.PolyClean (fun i => encode (x i)) (fun i => encode (y i)) := by
  obtain ⟨s,N,a,p,ht⟩ := h
  refine ⟨_,linear N,11*a+12,p,fun i => ?_⟩
  obtain ⟨k,z,hk,he,hh,hy⟩ := cleans N _ _ _ (ht i)
  refine ⟨k,z,?_,he,hh,hy⟩
  have hp : (x i).length + 1 ≤ (encode (x i)).length + 1 := by
    change (x i).length + 1 ≤ (PairCodec.pack (x i)).length + 1
    rw [PairCodec.pack_length]
    omega
  have ha := Nat.pow_le_pow_left hp p
  have hb : 1 ≤ ((encode (x i)).length+1)^p := Nat.one_le_pow _ _ (Nat.succ_pos _)
  rw [Nat.add_mul,Nat.mul_assoc]
  exact le_trans hk (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha))
    (by simpa only [Nat.mul_one] using (Nat.mul_le_mul_left 12 hb)))

private theorem clean {ι : Type} {x y : ι → Word} (h : PolyTransduces x y) :
    CleanBind.PolyClean x y :=
  CleanBind.compose_clean (CleanBind.compose_clean (PairCodec.encode_family x) (encoded_clean h))
    (PairCodec.decode_family y)

end PairSim

namespace Indexed
open PEqualBQP.UniformLanguages CleanBind
/-- The degree for the two consecutive runs only needs to dominate the
    first clock and the degree of the second clock evaluated on the first output. -/
private theorem bound {s : ℕ} {M : Machine s} {x y : Word} (a p b q : ℕ)
    (h : Clean M x y (a*(x.length+1)^p)) :
    b*(y.length+1)^q + (a*(x.length+1)^p + 1) ≤
      (b*(1+a)^q + (a+1)) * (x.length+1)^max p (max p 1*q) := by
  let n := x.length+1
  have hn : 1 ≤ n := Nat.succ_pos _
  have h₁ : n ≤ n^(max p 1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hn (le_max_right p 1)
  have h₂ := Nat.mul_le_mul_left a (Nat.pow_le_pow_right hn (le_max_left p 1))
  have hy : y.length+1 ≤ (1+a)*n^(max p 1) := by
    rw [Nat.add_mul,one_mul]
    have ho : y.length ≤ x.length+a*n^p := CleanBounds.output_bound M _ _ _ (forget h)
    change x.length+1 ≤ n^(max p 1) at h₁
    omega
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · apply le_trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_left hy q))
    rw [mul_pow,←pow_mul,←mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _))
  · rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _)))
      (Nat.one_le_pow _ _ hn)

private theorem trans {ι : Type} {x y z : ι → Word} (f : PolyTransduces x y)
    (g : PolyTransduces y z) : PolyTransduces x z := by
  obtain ⟨s,M,a,p,first⟩ := PairSim.clean f
  obtain ⟨r,N,b,q,last⟩ := g
  refine ⟨_, join M N, b*(1+a)^q+(a+1), max p (max p 1*q), fun i => ?_⟩
  exact CleanBind.bind M N _ _ _ _ _ _ (first i) (last i) (bound a p b q (first i))
end Indexed


private theorem comp_thm :
    ∀ (x1 : Type) (x2 x3 x4 : x1 → PEqualBQP.UniformLanguages.Word), PEqualBQP.UniformLanguages.PolyTransduces x2 x3 → PEqualBQP.UniformLanguages.PolyTransduces x3 x4 → PEqualBQP.UniformLanguages.PolyTransduces x2 x4 := by
  intro ι x y z h g
  exact Indexed.trans h g
end CompMod

namespace BitMod
open PEqualBQP.UniformLanguages Turing
open List (length_append length_cons length_replicate length_reverse flatMap_cons flatMap_nil singleton_append append_assoc append_nil cons_append)

namespace Head
private abbrev Config(s:ℕ):=TM0.Cfg (Option Bool) (Fin (s+1))
private def pad{A:Type} (step:A→Option A) (a:A):A:=
 (step a).getD a
private theorem some_run{A:Type}(step:A→Option A)(a b:A)(n:ℕ)
  (h:(flip bind step)^[n] (some a)=some b):(pad step)^[n] a=b:=by
 induction n generalizing b with
 | zero=>exact Option.some.inj h
 | succ n ih=>
  rw[Function.iterate_succ_apply'] at h ⊢
  cases he:(flip bind step)^[n] (some a) with
  | none=>
   rw[he] at h
   change (none:Option A)=some b at h
   cases h
  | some y=>
   rw[he] at h
   change step y=some b at h
   rw[ih y he]
   simp[pad,h]
private theorem pad_run{A:Type}(step:A→Option A)(a b:A)(t:ℕ)
  (ht:StateTransition.EvalsToInTime step a (some b) t) (hb:step b=none):
  (pad step)^[t] a=b:=by
 have h:=some_run step a b ht.steps ht.evals_in_steps
 have fixed (k:ℕ):(pad step)^[k] b=b:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw[Function.iterate_succ_apply',ih]; simp[pad,hb]
 rw[←Nat.sub_add_cancel ht.steps_le_m,Function.iterate_add_apply,h,fixed]
variable {s:ℕ}
private def start(s:ℕ) (x:Word):Config s:=TM0.init (x.map some)
private theorem head_after(M:Machine s)(x:Word)(b:Bool)(t:ℕ)
  (hout:OutputsWithin M x [b] t):
  ((pad (TM0.step M))^[t] (start s x)).Tape.head=some b:=by
 obtain ⟨z,⟨ht⟩,hb,hz⟩:=hout
 rw[pad_run (TM0.step M) (start s x) z t ht hb]
 have hh:=congrArg ListBlank.head hz
 rw[Tape.right₀,ListBlank.head_cons] at hh
 exact hh
private def nextQ(M:Machine s) (q:Fin (s+1)) (h:Option Bool):Fin (s+1):=
 match M q h with
 | none=>q
 | some (q',_)=>q'
private def cell(M:Machine s)(q:Fin (s+1))(h:Option Bool)(center:Bool)
  (left mid right:Option Bool):Option Bool:=
 match M q h with
 | none=>mid
 | some (_,.move .left)=>left
 | some (_,.move .right)=>right
 | some (_,.write a)=>if center then a else mid
private theorem stepQ(M:Machine s)(z:Config s):
  nextQ M z.q z.Tape.head=(pad (TM0.step M) z).q:=by
 rcases z with ⟨q,T⟩
 cases h:M q T.head with
 | none=>simp[nextQ,pad,TM0.step,h]
 | some p=>rcases p with ⟨q',a⟩; simp[nextQ,pad,TM0.step,h]
private theorem stepCell(M:Machine s)(z:Config s)(i:ℤ):
  cell M z.q z.Tape.head (decide (i=0))
   (z.Tape.nth (i-1)) (z.Tape.nth i) (z.Tape.nth (i+1))=
    (pad (TM0.step M) z).Tape.nth i:=by
 rcases z with ⟨q,T⟩
 cases h:M q T.head with
 | none=>simp[cell,pad,TM0.step,h]
 | some p=>
  rcases p with ⟨q',a⟩
  cases a with
  | move d=>cases d <;> simp[cell,pad,TM0.step,h]
  | write a=>simp[cell,pad,TM0.step,h,Tape.write_nth]
private abbrev Band(s r:ℕ):=Fin (s+1)×(Fin (2*r+1)→Option Bool)
private def project(r:ℕ) (z:Config s):Band s r:=
 (z.q,fun j=>z.Tape.nth ((j.val:ℤ)-r))
private def down(M:Machine s) (r:ℕ) (v:Band s (r+1)):Band s r:=
 let h:=v.2 ⟨r+1,by omega⟩
 (nextQ M v.1 h,fun j=>
  cell M v.1 h (decide (j.val=r))
   (v.2 ⟨j.val,by omega⟩)
   (v.2 ⟨j.val+1,by omega⟩)
   (v.2 ⟨j.val+2,by omega⟩))
private theorem down_project(M:Machine s)(r:ℕ)(z:Config s):
  down M r (project (r+1) z)=project r (pad (TM0.step M) z):=by
 apply Prod.ext
 ·simp[down,project,stepQ]
 ·funext j
  have hc:decide (j.val=r)=decide ((j.val:ℤ)-r=0):=by
   simp[sub_eq_zero]
  have hl:(j.val:ℤ)-↑(r+1:ℕ)=(j.val:ℤ)-r-1:=by omega
  have hm:((j.val+1:ℕ):ℤ)-↑(r+1:ℕ)=(j.val:ℤ)-r:=by omega
  have hr:((j.val+2:ℕ):ℤ)-↑(r+1:ℕ)=(j.val:ℤ)-r+1:=by omega
  simp only[down,project,sub_self,Tape.nth_zero,hc,hl,hm,hr,stepCell]
private def simulate(M:Machine s):(t:ℕ)→Band s t→Option Bool
 | 0,v=>v.2 0
 | r+1,v=>simulate M r (down M r v)
private theorem simulate_project(M:Machine s)(r:ℕ)(z:Config s):
  simulate M r (project r z)=((pad (TM0.step M))^[r] z).Tape.head:=by
 induction r generalizing z with
 | zero=>simp[simulate,project]
 | succ r ih=>rw[simulate,down_project,ih,Function.iterate_succ_apply]
private def load(s r:ℕ) (x:Word):Band s r:=
 (default,fun j=>if j.val<r then none else x[j.val-r]?)
private theorem init_rel(s:ℕ)(x:Word)(i:ℤ):
  (start s x).Tape.nth i=if i<0 then none else x[i.toNat]?:=by
 cases i with
 | ofNat n=>
  change (Tape.mk' (ListBlank.mk []) (ListBlank.mk (x.map some))).nth (n:ℤ)=_
  rw[Tape.mk'_nth_nat,ListBlank.nth_mk,List.getI_eq_getElem?_getD,List.getElem?_map]
  rw[ite_eq_right (not_lt.mpr (Int.natCast_nonneg n):¬Int.ofNat n<0)]
  change (x[n]?.map some).getD default=x[n]?
  cases x[n]? <;> rfl
 | negSucc n=>
  change (ListBlank.mk ([]:List (Option Bool))).nth n=_
  rw[ite_eq_left (by omega:Int.negSucc n<0),ListBlank.nth_mk,List.getI_nil]
  rfl
private theorem load_project(s r:ℕ)(x:Word):
  load s r x=project r (start s x):=by
 apply Prod.ext
 ·rfl
 ·funext j
  dsimp only[load,project]
  rw[init_rel]
  have ht:((j.val:ℤ)-r).toNat=j.val-r:=by omega
  have hlt:((j.val:ℤ)-r<0)↔j.val<r:=by omega
  simp only[ht,hlt]
private theorem simulate_correct(M:Machine s)(x:Word)(b:Bool)(t:ℕ)
  (h:OutputsWithin M x [b] t):simulate M t (load s t x)=some b:=by
 rw[load_project,simulate_project,head_after M x b t h]
private abbrev Wiring(n G:ℕ):=
 (i:Fin G)→Fin (n+1+i.val)×Fin (n+1+i.val)
variable {n G:ℕ}
private def wireGate(p:Wiring n G)(i:Fin G):Nand (n+(G+1)) where
 a:=⟨(p i).1.val,by omega⟩
 b:=⟨(p i).2.val,by omega⟩
 dst:=⟨n+1+i.val,by omega⟩
 a_ne:=by
  intro e
  have h:=congrArg Fin.val e
  change (p i).1.val=n+1+i.val at h
  omega
 b_ne:=by
  intro e
  have h:=congrArg Fin.val e
  change (p i).2.val=n+1+i.val at h
  omega
private def assemble(p:Wiring n G):Program Nand n:=
 ⟨G+1,⟨n+G,by omega⟩,List.ofFn (wireGate p)⟩
private theorem assemble_length(p:Wiring n G):(assemble p).gates.length=G:=
 List.length_ofFn
private theorem assemble_fresh(p:Wiring n G):Fresh (assemble p):=by
 unfold Fresh
 dsimp only[assemble]
 constructor
 ·intro g hg
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hg
  change n≤n+1+i.val
  omega
 ·rw[List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw[List.getElem_ofFn,List.getElem_ofFn]
  intro e
  have h:=congrArg Fin.val e
  change n+1+i=n+1+j at h
  omega
end Head
open PEqualBQP
namespace Head
variable {n G:ℕ}
private def GateEqs(p:Wiring n G) (w:Bits (n+(G+1))):Prop:=
 ∀i:Fin G,w (wireGate p i).dst=(wireGate p i).value w
private theorem prefix_correct(p:Wiring n G)(u w:Bits (n+(G+1)))
  (hstart:∀q:Fin (n+(G+1)),q.val≤n→u q=w q)
  (heq:GateEqs p w) (k:ℕ) (hk:k≤G):
  ∀q:Fin (n+(G+1)),q.val<n+1+k→
   runNand ((List.ofFn (wireGate p)).take k) u q=w q:=by
 induction k with
 | zero=>
  intro q hq
  simpa only[List.take_zero,runNand,List.foldl_nil] using hstart q (by omega)
 | succ k ih=>
  intro q hq
  have hkg:k<G:=hk
  have hl:k<(List.ofFn (wireGate p)).length:=by
   rw[List.length_ofFn]
   exact hkg
  rw[List.take_succ_eq_append_getElem hl,List.getElem_ofFn]
  let i:Fin G:=⟨k,hkg⟩
  let g:=wireGate p i
  let v:=runNand ((List.ofFn (wireGate p)).take k) u
  unfold runNand
  rw[List.foldl_append]
  change g.write v q=w q
  by_cases e:q=g.dst
  ·subst q
   have ha:v g.a=w g.a:=ih (by omega) g.a (p i).1.isLt
   have hb:v g.b=w g.b:=ih (by omega) g.b (p i).2.isLt
   have hw:w g.dst=g.value w:=heq i
   rw[Nand.write,Function.update_self,hw]
   simp only[Nand.value,ha,hb]
  ·rw[Nand.write,Function.update_of_ne e]
   have ne:q.val≠n+1+k:=fun h=>e (Fin.ext h)
   exact ih (by omega) q (by omega)
private theorem assemble_run(p:Wiring n G)(u w:Bits (n+(G+1)))
  (hstart:∀q:Fin (n+(G+1)),q.val≤n→u q=w q)
  (heq:GateEqs p w):
  runNand (assemble p).gates u=w:=by
 funext q
 have h:=prefix_correct p u w hstart heq G (le_refl _) q (by omega)
 rw[List.take_of_length_le (by rw[List.length_ofFn])] at h
 exact h
private theorem assemble_run_input(x:Word)(p:Wiring x.length G)
  (w:Bits (x.length+(G+1)))
  (hin:∀j:Fin x.length,w ⟨j.val,by omega⟩=if x[j.val] then 1 else 0)
  (hz:w ⟨x.length,by omega⟩=0)
  (heq:GateEqs p w):
  runNand (assemble p).gates (initial x (G+1))=w:=by
 refine assemble_run p _ _ ?_ heq
 intro q hq
 rcases lt_or_eq_of_le hq with h | h
 ·unfold initial
  rw[dite_eq_left h]
  exact (hin ⟨q.val,h⟩).symm
 ·have e:q=⟨x.length,by omega⟩:=Fin.ext h
  rw[e,hz]
  simp[initial]
end Head

namespace Lut
open PEqualBQP
private inductive ExprB(I:Type) where
 | zero
 | key (i:I)
 | nand (a b:ExprB I)
namespace ExprB
variable {I:Type}
private def eval(x:I→Fin 2):ExprB I→Fin 2
 | .zero=>0
 | .key i=>x i
 | .nand a b=>1-eval x a*eval x b
private def inv(a:ExprB I):=nand a a
end ExprB
end Lut
namespace Lut
open PEqualBQP
private abbrev Code:=List (ℕ×ℕ)
private def Holds(p:ℕ→ℕ×ℕ→Prop)(b:ℕ):Code→Prop
 | []=>True
 | g::gs=>p b g∧Holds p (b+1) gs
private theorem holdsCat(p:ℕ→ℕ×ℕ→Prop)(b:ℕ)(u v:Code):
  Holds p b (u++v)↔Holds p b u∧Holds p (b+u.length) v:=by
 induction u generalizing b with
 | nil=>simp[Holds]
 | cons a u ih=>
  simp only[cons_append,Holds,ih,length_cons,and_assoc]
  rw[show b+1+u.length=b+(u.length+1) by omega]
private theorem holdsIx{p:ℕ→ℕ×ℕ→Prop}{b:ℕ}{gs:Code}(h:Holds p b gs)
  (i:ℕ) (hi:i<gs.length):p (b+i) gs[i]:=by
 induction gs generalizing i b with
 | nil=>simp at hi
 | cons g gs ih=>
  cases i with
  | zero=>exact h.1
  | succ i=>
   rw[List.getElem_cons_succ,show b+i.succ=b+1+i by omega]
   exact ih h.2 i (by simpa using hi)
private def Prior(b:ℕ) (g:ℕ×ℕ):=g.1<b∧g.2<b
private def SatB(v:ℕ→Fin 2) (b:ℕ) (g:ℕ×ℕ):=
 v b=1-v g.1*v g.2
namespace ExprB
variable {I:Type}
private def cost:ExprB I→ℕ
 | .zero | .key _=>0
 | .nand a b=>cost a+cost b+1
private def output(r:I→ℕ)(z start:ℕ):ExprB I→ℕ
 | .zero=>z
 | .key i=>r i
 | .nand a b=>start+cost a+cost b
private def emit(r:I→ℕ)(z start:ℕ):ExprB I→Code
 | .zero | .key _=>[]
 | .nand a b=>emit r z start a++emit r z (start+cost a) b++
   [(output r z start a,output r z (start+cost a) b)]
variable (r:I→ℕ)(z start:ℕ)
@[local simp] private theorem emit_length (t:ExprB I):
  (emit r z start t).length=cost t:=by
 induction t generalizing start <;> simp[emit,cost,Nat.add_assoc, *]
private theorem output_lt(t:ExprB I)(hz:z<start)(hr:∀i,r i<start):
  output r z start t<start+cost t:=by
 cases t with
 | zero=>exact hz
 | key i=>exact hr i
 | nand a b=>simp only[output,cost]; omega
private theorem emit_before(t:ExprB I)(hz:z<start)(hr:∀i,r i<start):
  Holds Prior start (emit r z start t):=by
 induction t generalizing start with
 | zero | key=>exact True.intro
 | nand a b ha hb=>
  have hz':z<start+cost a:=by omega
  have hr':∀i,r i<start+cost a:=fun i=>by have:=hr i; omega
  rw[emit,holdsCat,holdsCat,length_append,emit_length,emit_length]
  refine ⟨⟨ha start hz hr,hb _ hz' hr'⟩,⟨⟨?_,?_⟩,trivial⟩⟩
  ·have:=output_lt r z start a hz hr
   omega
  ·have:=output_lt r z (start+cost a) b hz' hr'
   omega
private theorem emit_value(t:ExprB I)(v:ℕ→Fin 2)(hz:v z=0)
  (h:Holds (SatB v) start (emit r z start t)):
  v (output r z start t)=eval (v∘r) t:=by
 induction t generalizing start with
 | zero=>exact hz
 | key=>rfl
 | nand a b ha hb=>
  rw[emit,holdsCat,holdsCat,length_append,emit_length,emit_length] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩:=h
  have last:=h₃.1
  simp only[SatB,←Nat.add_assoc,ha start h₁,hb (start+cost a) h₂] at last
  exact last
private def block(t:ExprB I):Code:=
 let q:=output r z start t
 let j:=start+cost t
 emit r z start t++[(q,q),(j,j)]
@[local simp] private theorem block_length (t:ExprB I):
  (block r z start t).length=cost t+2:=by simp[block]
private theorem block_before(t:ExprB I)(hz:z<start)(hr:∀i,r i<start):
  Holds Prior start (block r z start t):=by
 unfold block
 rw[holdsCat,emit_length]
 have h:=output_lt r z start t hz hr
 exact ⟨emit_before r z start t hz hr,⟨h,h⟩,⟨Nat.lt_succ_self _,Nat.lt_succ_self _⟩,trivial⟩
private theorem block_value(t:ExprB I)(v:ℕ→Fin 2)(hz:v z=0)
  (h:Holds (SatB v) start (block r z start t)):
  v (start+cost t+1)=eval (v∘r) t:=by
 unfold block at h
 rw[holdsCat,emit_length] at h
 have h₁:=h.2.1
 have h₂:=h.2.2.1
 simp only[SatB] at h₁ h₂
 rw[h₂,h₁,emit_value r z start t v hz h.1]
 exact (by decide:∀a:Fin 2,1-(1-a*a)*(1-a*a)=a) _
end ExprB
end Lut
namespace Lut.ExprB
variable {I:Type}
private def mux(i:I) (yes no:ExprB I):ExprB I:=
 nand (nand (key i) yes) (nand (inv (key i)) no)
private theorem eval_mux(x:I→Fin 2)(i:I)(yes no:ExprB I):
  eval x (mux i yes no)=if x i=1 then eval x yes else eval x no:=by
 have h:∀a y n:Fin 2,
   1-(1-a*y)*(1-(1-a*a)*n)=if a=1 then y else n:=by decide
 exact h _ _ _
private def build [DecidableEq I] (f:(I→Fin 2)→Fin 2)(a:I→Fin 2):
  List I→ExprB I
 | []=>if f a=1 then inv zero else zero
 | i::is=>mux i (build f (Function.update a i 1) is)
           (build f (Function.update a i 0) is)
private theorem build_ok [DecidableEq I] (f:(I→Fin 2)→Fin 2)(a x:I→Fin 2)(is:List I)
  (h:∀j,j ∉ is→a j=x j):eval x (build f a is)=f x:=by
 induction is generalizing a with
 | nil=>
  have he:a=x:=funext fun j=>h j (by simp)
  subst a
  rw[build]
  split
  ·rename_i e
   rw[e]
   rfl
  ·rename_i e
   exact (by decide:∀b:Fin 2,b≠1→0=b) _ e
 | cons i is ih=>
  have good:eval x (build f (Function.update a i (x i)) is)=f x:=by
   apply ih
   intro j hj
   by_cases e:j=i
   ·subst j
    exact Function.update_self _ _ _
   ·rw[Function.update_of_ne e]
    exact h j (by simp[e,hj])
  rw[build,eval_mux]
  split
  ·rename_i e
   rw[e] at good
   exact good
  ·rename_i e
   have e0:=(by decide:∀b:Fin 2,b≠1→b=0) _ e
   rw[e0] at good
   exact good
end Lut.ExprB
namespace BitsIn
open Head Lut
variable {s r:ℕ}
private def bit(x:Bool):Fin 2:=if x then 1 else 0
private def symbol(h:Option Bool) (b:Bool):Fin 2:=
 if b then bit (h.getD false) else bit h.isSome
private def sRead(x:Bool→Fin 2):Option Bool:=
 if x false=1 then some (decide (x true=1)) else none
private theorem read_symbol(h:Option Bool):sRead (symbol h)=h:=by
 cases h with
 | none=>rfl
 | some b=>cases b <;> rfl
private def oneHot(q i:Fin (s+1)):Fin 2:=if i=q then 1 else 0
private def readQ(x:Fin (s+1)→Fin 2):Fin (s+1):=
 ∑ i,if x i=1 then i else 0
private theorem read_q(q:Fin (s+1)):readQ (oneHot q)=q:=by
 simp[readQ,oneHot]
private abbrev Ctrl(s:ℕ):=Fin (s+1) ⊕ Bool
private abbrev Cell(s:ℕ):=Ctrl s ⊕ (Unit ⊕ (Fin 3×Bool))
private def ctrlInput(q:Fin (s+1)) (h:Option Bool):Ctrl s→Fin 2:=
 Sum.elim (oneHot q) (symbol h)
private def cellInput(q:Fin (s+1))(h:Option Bool)(center:Bool)
  (nearby:Fin 3→Option Bool):Cell s→Fin 2:=
 Sum.elim (ctrlInput q h)
  (Sum.elim (fun _=>bit center) (fun p=>symbol (nearby p.1) p.2))
private def ctrlTable(M:Machine s) (i:Fin (s+1)) (x:Ctrl s→Fin 2):Fin 2:=
 oneHot (nextQ M (readQ (fun j=>x (.inl j))) (sRead (fun b=>x (.inr b)))) i
private def cellTable(M:Machine s) (b:Bool) (x:Cell s→Fin 2):Fin 2:=
 let q:=readQ (fun j=>x (.inl (.inl j)))
 let h:=sRead (fun k=>x (.inl (.inr k)))
 let center:=decide (x (.inr (.inl ()))=1)
 let read (d:Fin 3):=sRead (fun k=>x (.inr (.inr (d,k))))
 symbol (cell M q h center (read 0) (read 1) (read 2)) b
private def controls(s:ℕ):List (Ctrl s):=
 (List.finRange (s+1)).map Sum.inl++[.inr false,.inr true]
private def cells(s:ℕ):List (Cell s):=
 (controls s).map Sum.inl++[.inr (.inl ())]++
  (List.finRange 3).flatMap (fun i=>[.inr (.inr (i,false)),.inr (.inr (i,true))])
private theorem controls_all(s:ℕ) (i:Ctrl s):i∈controls s:=by
 rcases i with i | (_ | _) <;> simp[controls]
private theorem cells_all(s:ℕ) (i:Cell s):i∈cells s:=by
 rcases i with i | u | ⟨j,b⟩
 ·exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (controls_all s i)))
 ·cases u
  simp[cells]
 ·cases b <;> simp[cells]
private def cForm(M:Machine s) (i:Fin (s+1)):ExprB (Ctrl s):=
 ExprB.build (ctrlTable M i) (fun _=>0) (controls s)
private def sForm(M:Machine s) (b:Bool):ExprB (Cell s):=
 ExprB.build (cellTable M b) (fun _=>0) (cells s)
private theorem ctrl_eval(M:Machine s)(i:Fin (s+1))(x:Ctrl s→Fin 2):
  ExprB.eval x (cForm M i)=ctrlTable M i x:=
 ExprB.build_ok _ _ _ _ (fun j h=>False.elim (h (controls_all s j)))
private theorem cell_eval(M:Machine s)(b:Bool)(x:Cell s→Fin 2):
  ExprB.eval x (sForm M b)=cellTable M b x:=
 ExprB.build_ok _ _ _ _ (fun j h=>False.elim (h (cells_all s j)))
private theorem ctrl_correct(M:Machine s)(i q:Fin (s+1))(h:Option Bool):
  ExprB.eval (ctrlInput q h) (cForm M i)=oneHot (nextQ M q h) i:=by
 rw[ctrl_eval]
 change oneHot (nextQ M (readQ (oneHot q)) (sRead (symbol h))) i=_
 rw[read_q,read_symbol]
private theorem cell_correct(M:Machine s)(b:Bool)(q:Fin (s+1))(h:Option Bool)
  (center:Bool) (nearby:Fin 3→Option Bool):
  ExprB.eval (cellInput q h center nearby) (sForm M b)=
   symbol (cell M q h center (nearby 0) (nearby 1) (nearby 2)) b:=by
 rw[cell_eval]
 change symbol (cell M (readQ (oneHot q)) (sRead (symbol h)) (decide (bit center=1))
  (sRead (symbol (nearby 0))) (sRead (symbol (nearby 1)))
  (sRead (symbol (nearby 2)))) b=_
 have hc:decide (bit center=1)=center:=by cases center <;> rfl
 rw[read_q,read_symbol,hc,read_symbol,read_symbol,read_symbol]
private abbrev KeyW(s r:ℕ):=Fin (s+1) ⊕ (Fin (2*r+1)×Bool)
private abbrev Signals(s r:ℕ):=KeyW s r→Fin 2
private abbrev Source(I:Type):=Bool ⊕ I
private def readSrc{I:Type} (x:I→Fin 2):Source I→Fin 2:=Sum.elim bit x
private def encode(v:Band s r):Signals s r:=
 Sum.elim (oneHot v.1) (fun p=>symbol (v.2 p.1) p.2)
private def cWire(r:ℕ):Ctrl s→KeyW s (r+1)
 | .inl i=>.inl i
 | .inr b=>.inr (⟨r+1,by omega⟩,b)
private def sWire(r:ℕ)(j:Fin (2*r+1)):Cell s→Source (KeyW s (r+1))
 | .inl i=>.inr (cWire r i)
 | .inr (.inl _)=>.inl (decide (j.val=r))
 | .inr (.inr (d,b))=>.inr (.inr (⟨j.val+d.val,by omega⟩,b))
private theorem ctrl_ports(v:Band s (r+1)):
  (encode v∘cWire r)=ctrlInput v.1 (v.2 ⟨r+1,by omega⟩):=by
 funext p
 cases p <;> rfl
private theorem cell_ports(v:Band s (r+1))(j:Fin (2*r+1)):
  (readSrc (encode v)∘sWire r j)=
   cellInput v.1 (v.2 ⟨r+1,by omega⟩) (decide (j.val=r))
    (fun d=>v.2 ⟨j.val+d.val,by omega⟩):=by
 funext p
 rcases p with (i | b) | u | ⟨d,b⟩ <;> rfl
private def layer(M:Machine s)(r:ℕ)(x:Signals s (r+1)):
  Signals s r
 | .inl i=>ExprB.eval (x∘cWire r) (cForm M i)
 | .inr (j,b)=>ExprB.eval (readSrc x∘sWire r j) (sForm M b)
private theorem layer_correct(M:Machine s)(r:ℕ)(v:Band s (r+1)):
  layer M r (encode v)=encode (down M r v):=by
 funext p
 rcases p with i | ⟨j,b⟩
 ·rw[layer,ctrl_ports,ctrl_correct]
  rfl
 ·rw[layer,cell_ports,cell_correct]
  rfl
private def inWire(s r n:ℕ):KeyW s r→Source (Fin n)
 | .inl i=>.inl (decide (i=0))
 | .inr (j,b)=>
  if j.val<r then .inl false
  else if h:j.val-r<n then
   if b then .inr ⟨j.val-r,h⟩ else .inl true
  else .inl false
private def inBits(x:Word):Fin x.length→Fin 2:=fun i=>bit (x.get i)
private theorem load_correct(s r:ℕ)(x:Word):
  (readSrc (inBits x)∘inWire s r x.length)=encode (load s r x):=by
 funext p
 rcases p with i | ⟨j,b⟩
 ·change bit (decide (i=0))=oneHot (0:Fin (s+1)) i
  simp[bit,oneHot]
 ·change readSrc (inBits x) (inWire s r x.length (.inr (j,b)))=
   symbol (if j.val<r then none else x[j.val-r]?) b
  by_cases left:j.val<r
  ·rw[inWire,ite_eq_left left,ite_eq_left left]
   cases b <;> rfl
  ·rw[inWire,ite_eq_right left,ite_eq_right left]
   by_cases inside:j.val-r<x.length
   ·rw[dite_eq_left inside,List.getElem?_eq_getElem inside]
    cases b <;> rfl
   ·rw[dite_eq_right inside,List.getElem?_eq_none (Nat.le_of_not_gt inside)]
    cases b <;> rfl
private def runBits(M:Machine s):(r:ℕ)→Signals s r→Fin 2
 | 0,x=>x (.inr (0,true))
 | r+1,x=>runBits M r (layer M r x)
private theorem run_correct(M:Machine s)(r:ℕ)(v:Band s r):
  runBits M r (encode v)=symbol (simulate M r v) true:=by
 induction r with
 | zero=>rfl
 | succ r ih=>rw[runBits,layer_correct,ih,simulate]
private def outBit(M:Machine s) (t n:ℕ) (x:Fin n→Fin 2):Fin 2:=
 runBits M t (readSrc x∘inWire s t n)
private theorem circuitBit_decides(M:Machine s)(t:ℕ)(x:Word)(b:Bool)
  (h:OutputsWithin M x [b] t):outBit M t x.length (inBits x)=bit b:=by
 rw[outBit,load_correct,run_correct,simulate_correct M x b t h]
 rfl
end BitsIn
namespace Net
open BitsIn Lut
private def pins{I:Type} (z:ℕ) (r:I→ℕ):Source I→ℕ:=
 Sum.elim (fun b=>if b then z+1 else z) r
private theorem pins_eval{I:Type}(z:ℕ)(r:I→ℕ)(v:ℕ→Fin 2)
  (hz:v z=0) (ho:v (z+1)=1):v∘pins z r=readSrc (v∘r):=by
 funext p
 rcases p with (_ | _) | i
 ·exact hz
 ·exact ho
 ·rfl
private theorem pins_before{I:Type}{z start:ℕ}{r:I→ℕ}
  (hz:z+1<start) (hr:∀i,r i<start):∀p:Source I,pins z r p<start:=by
 rintro ((_ | _) | i)
 ·exact Nat.lt_trans (Nat.lt_succ_self z) hz
 ·exact hz
 ·exact hr i
end Net
namespace Lut
open PEqualBQP Head
private def toWiring{n:ℕ}(code:Code)(h:Holds Prior (n+1) code):
  Wiring n code.length:=
 fun i=>
  (⟨code[i.val].1,(holdsIx h i.val i.isLt).1⟩,
   ⟨code[i.val].2,(holdsIx h i.val i.isLt).2⟩)
private theorem extend{b:ℕ}{code:Code}(h:Holds Prior b code)(u:ℕ→Fin 2):
  ∃v:ℕ→Fin 2,(∀j,j<b→v j=u j)∧Holds (SatB v) b code:=by
 induction code generalizing b u with
 | nil=>exact ⟨u,fun _ _=>rfl,trivial⟩
 | cons g gs ih=>
  let w:=Function.update u b (1-u g.1*u g.2)
  obtain ⟨v,hv,ht⟩:=ih h.2 w
  have hvu (j:ℕ) (hj:j<b):v j=u j:=by
   rw[hv j (by omega)]
   exact Function.update_of_ne (Nat.ne_of_lt hj) _ _
  refine ⟨v,hvu,?_,ht⟩
  unfold SatB
  rw[hvu g.1 h.1.1,hvu g.2 h.1.2,hv b (by omega)]
  exact Function.update_self _ _ _
private theorem toWiring_equations{n:ℕ}{code:Code}(h:Holds Prior (n+1) code)
  {v:ℕ→Fin 2} (hv:Holds (SatB v) (n+1) code):
  GateEqs (toWiring code h) (fun j=>v j.val):=by
 intro i
 exact holdsIx hv i.val i.isLt
private theorem code_run(x:Word){code:Code}(h:Holds Prior (x.length+1) code)
  (v:ℕ→Fin 2)
  (hin:∀j:Fin x.length,v j.val=if x[j.val] then 1 else 0)
  (hz:v x.length=0) (hv:Holds (SatB v) (x.length+1) code):
  runNand (assemble (toWiring code h)).gates (initial x (code.length+1))=
   (fun i=>v i.val):=
 assemble_run_input x (toWiring code h) _ hin hz (toWiring_equations h hv)
private theorem realize(x:Word)(code:Code)(h:Holds Prior (x.length+1) code):
  ∃v:ℕ→Fin 2,
   (∀j:Fin x.length,v j.val=if x[j.val] then 1 else 0)∧
   v x.length=0∧
   Holds (SatB v) (x.length+1) code∧
   runNand (assemble (toWiring code h)).gates (initial x (code.length+1))
    (assemble (toWiring code h)).output=v (x.length+code.length):=by
 let u:ℕ→Fin 2:=fun i=>if h:i<x.length then (if x[i] then 1 else 0) else 0
 obtain ⟨v,hp,hv⟩:=extend h u
 have hin (j:Fin x.length):v j.val=if x[j.val] then 1 else 0:=by
  rw[hp _ (by omega)]
  simp only[u,dite_eq_left j.isLt]
 have hz:v x.length=0:=by
  rw[hp _ (by omega)]
  simp[u]
 refine ⟨v,hin,hz,hv,?_⟩
 rw[code_run x h v hin hz hv]
 rfl
end Lut
namespace SizeBd
private abbrev Cfg(s:ℕ):=TM0.Cfg (Option Bool) (Fin (s+1))
private abbrev tick{s:ℕ} (M:Machine s) (v:Option (Cfg s)):=v.bind (TM0.step M)
private def clearFrom(T:Tape (Option Bool)) (n:ℕ):Prop:=
 ∀i:ℕ,n≤ i→T.nth (i:ℤ)=none
private theorem advance{s:ℕ}(M:Machine s)(u v:Cfg s)(n:ℕ)
  (h:TM0.step M u=some v) (hc:clearFrom u.Tape n):
  clearFrom v.Tape (n+1):=by
 simp only[TM0.step,Option.map_eq_some_iff] at h
 rcases h with ⟨⟨r,act⟩,hm,rfl⟩
 intro i hi
 cases act with
 | write a=>
  change (u.Tape.write a).nth (i:ℤ)=none
  rw[Tape.write_nth,ite_eq_right (by omega)]
  exact hc i (by omega)
 | move d=>
  change (u.Tape.move d).nth (i:ℤ)=none
  cases d with
  | left=>
   rw[Tape.move_left_nth,show (i:ℤ)-1=((i-1:ℕ):ℤ) by omega]
   exact hc _ (by omega)
  | right=>
   rw[Tape.move_right_nth,show (i:ℤ)+1=((i+1:ℕ):ℤ) by omega]
   exact hc _ (by omega)
private theorem emptyArea{s:ℕ}(M:Machine s)(w:Word)(k:ℕ)(z:Cfg s)
  (h:(tick M)^[k] (some (TM0.init (w.map some)))=some z):
  clearFrom z.Tape (w.length+k):=by
 induction k generalizing z with
 | zero=>
  simp only[Function.iterate_zero_apply,Option.some.injEq] at h
  subst z
  intro i hi
  change (Tape.mk' (ListBlank.mk []) (ListBlank.mk (w.map some))).nth (i:ℤ)=none
  rw[Tape.mk'_nth_nat,ListBlank.nth_mk]
  exact List.getI_eq_default _ (by simpa using hi)
 | succ k ih=>
  rw[Function.iterate_succ_apply'] at h
  cases ht:(tick M)^[k] (some (TM0.init (w.map some))) with
  | none=>
   rw[ht] at h
   change (none:Option (Cfg s))=some z at h
   cases h
  | some u=>
   rw[ht] at h
   exact advance M u z (w.length+k) h (ih u ht)
private theorem output_bound{s:ℕ}(M:Machine s)(w v:Word)(t:ℕ)
  (h:OutputsWithin M w v t):v.length≤w.length+t:=by
 rcases h with ⟨z,⟨⟨⟨k,he⟩,hle⟩⟩,_,hr⟩
 change k≤t at hle
 by_contra! hgt
 have hm:w.length+t<(v.map some).length:=by simpa using hgt
 have hb:=emptyArea M w k z he (w.length+t) (by omega)
 rw[←Tape.right₀_nth,hr,ListBlank.nth_mk,List.getI_eq_getElem _ hm,
   List.getElem_map] at hb
 cases hb
private theorem header{G:ℕ→Type}{n:ℕ}(C:Program G n)(encode:∀{w},G w→Word):
  C.ancillas+C.gates.length+C.output.val+3≤(C.code encode).length:=by
 simp only[Program.code,field,length_append,length_replicate,
  length_cons,List.length_nil]
 omega
private theorem clock_size{G:ℕ→Type}{s n c k:ℕ}(M:Machine s)(C:Program G n)
  (encode:∀{w},G w→Word)
  (h:OutputsWithin M (List.replicate n true) (C.code encode) (c*(n+1)^k)):
  n+C.ancillas+C.gates.length≤(c+2)*(n+1)^(max 1 k):=by
 have hcode:=header C encode
 have hlen:=output_bound M _ _ _ h
 rw[length_replicate] at hlen
 have hp:0<n+1:=Nat.succ_pos _
 have h1:n+1≤(n+1)^(max 1 k):=by
  simpa only[pow_one] using (Nat.pow_le_pow_right hp (le_max_left 1 k))
 have hk:=Nat.mul_le_mul_left c (Nat.pow_le_pow_right hp (le_max_right 1 k))
 rw[Nat.add_mul]
 omega
private theorem uniform_polySize{G:ℕ→Type}(F:∀n,Program G n)
  (encode:∀{w},G w→Word) (h:Uniform F encode):PolySize F:=by
 obtain ⟨s,M,c,k,run⟩:=h
 refine ⟨c+2,max 1 k,fun n=>?_⟩
 apply clock_size M (F n) encode
 simpa only[length_replicate] using run n
end SizeBd
namespace Net
open Lut Head BitsIn
private def gateW(b:ℕ) (g:ℕ×ℕ):Word:=
 field 0++field g.1++field g.2++field b
private def stream(b:ℕ):Code→Word
 | []=>[]
 | g::gs=>gateW b g++stream (b+1) gs
private theorem streamCat(b:ℕ)(u v:Code):
  stream b (u++v)=stream b u++stream (b+u.length) v:=by
 induction u generalizing b with
 | nil=>simp[stream]
 | cons g gs ih=>
  simp only[cons_append,stream,ih,length_cons,append_assoc]
  rw[show b+1+gs.length=b+(gs.length+1) by omega]
private theorem stream_ofFn(b:ℕ)(gs:Code):
  stream b gs=
   (List.ofFn (fun i:Fin gs.length=>gateW (b+i.val) gs[i.val])).flatten:=by
 induction gs generalizing b with
 | nil=>rfl
 | cons g gs ih=>
  have shift (i:ℕ):b+1+i=b+(i+1):=by omega
  simp only[stream,ih,length_cons,List.ofFn_succ,List.flatten_cons,
   Fin.val_zero,Nat.add_zero,List.getElem_cons_zero,Fin.val_succ,
   List.getElem_cons_succ,shift]
private def serial(n:ℕ) (gs:Code):Word:=
 field (gs.length+1)++field (n+gs.length)++field gs.length++stream (n+1) gs
private theorem serial_eq(n:ℕ)(gs:Code)(h:Holds Prior (n+1) gs):
  serial n gs=(assemble (toWiring gs h)).code Nand.code:=by
 rw[serial,stream_ofFn,Program.code,assemble_length]
 simp only[assemble,List.flatMap_def,List.map_ofFn]
 rfl
variable {s:ℕ}
private def Spec(M:Machine s) (t n:ℕ) (gs:Code):Prop:=
 Holds Prior (n+1) gs∧∀v:ℕ→Fin 2,v n=0→
  Holds (SatB v) (n+1) gs→
  v (n+gs.length)=outBit M t n (v∘Fin.val)
private def UW(M:Machine s) (c k:ℕ):Prop:=
 ∃gs:ℕ→Code,
  (∀n,Spec M (c*(n+1)^k) n (gs n))∧
  PolyTransduces (fun n=>List.replicate n true) (fun n=>serial n (gs n))
private def UC:Prop:=
 ∀(s:ℕ) (M:Machine s) (c k:ℕ),UW M c k
private theorem from_witness(M:Machine s)(c k:ℕ)(h:UW M c k):
  ∃F:∀n,Program Nand n,Uniform F Nand.code∧PolySize F∧
   (∀n,Fresh (F n))∧
   ∀x:Word,answer F x=outBit M (c*(x.length+1)^k) x.length (inBits x):=by
 obtain ⟨gs,hs,ht⟩:=h
 let F:=fun n=>assemble (toWiring (gs n) (hs n).1)
 have hu:Uniform F Nand.code:=by
  have eq:(fun n=>serial n (gs n))=(fun n=>(F n).code Nand.code):=
   funext fun n=>serial_eq n (gs n) (hs n).1
  rw[eq] at ht
  exact ht
 refine ⟨F,hu,SizeBd.uniform_polySize F Nand.code hu,fun n=>assemble_fresh _,?_⟩
 intro x
 obtain ⟨v,hi,hz,hv,ho⟩:=realize x (gs x.length) (hs x.length).1
 have he:v∘(@Fin.val x.length)=inBits x:=funext hi
 exact ho.trans (((hs x.length).2 v hz hv).trans (congrArg (outBit M _ x.length) he))
private theorem uniform_bit(h:UC)(f:Word→Bool)
  (hf:PolyTransduces id (fun x=>[f x])):
  ∃F:∀n,Program Nand n,Uniform F Nand.code∧PolySize F∧
   (∀n,Fresh (F n))∧∀x,answer F x=if f x then 1 else 0:=by
 obtain ⟨m,M,c,k,ht⟩:=hf
 obtain ⟨F,hu,hs,hfr,ha⟩:=from_witness M c k (h m M c k)
 refine ⟨F,hu,hs,hfr,fun x=>?_⟩
 exact (ha x).trans (circuitBit_decides M (c*(x.length+1)^k) x (f x) (ht x))
end Net

namespace Plan
open BitsIn
private def kIx{s t:ℕ}:KeyW s t→ℕ
 | .inl q=>q.val
 | .inr (j,b)=>s+1+j.val*2+(if b then 1 else 0)
private theorem keyIndex_lt{s t:ℕ}(i:KeyW s t):
  kIx i<(s+1)+(2*t+1)*2:=by
 rcases i with q | ⟨j,b⟩
 ·rw[kIx]
  omega
 ·cases b <;> simp only[kIx,Bool.false_eq_true,↓reduceIte] <;> omega
private def keyAt(s t:ℕ) (k:Fin ((s+1)+(2*t+1)*2)):KeyW s t:=
 if h:k.val<s+1 then .inl ⟨k.val,h⟩
 else .inr (⟨(k.val-(s+1)) / 2,by omega⟩,decide ((k.val-(s+1)) % 2=1))
private theorem keyIndex_keyAt(s t:ℕ)(k:Fin ((s+1)+(2*t+1)*2)):
  kIx (keyAt s t k)=k.val:=by
 unfold keyAt
 split
 ·rfl
 ·rw[kIx]
  split <;> simp only[decide_eq_true_eq] at*<;> omega
private theorem keyAt_keyIndex{s t:ℕ}(i:KeyW s t):
  keyAt s t ⟨kIx i,keyIndex_lt i⟩=i:=by
 rcases i with q | ⟨j,b⟩
 ·simp[keyAt,kIx,q.isLt]
 ·have h:¬kIx (s:=s) (t:=t) (.inr (j,b))<s+1:=by
   rw[kIx]
   omega
  unfold keyAt
  rw[dite_eq_right h]
  apply congrArg Sum.inr
  apply Prod.ext
  ·apply Fin.ext
   simp only[kIx]
   split <;> omega
  ·cases b <;> simp only[kIx,Bool.false_eq_true,↓reduceIte,decide_eq_false_iff_not,
    decide_eq_true_eq] <;> omega
private def keys(s t:ℕ):List (KeyW s t):=List.ofFn (keyAt s t)
private theorem keys_length(s t:ℕ):(keys s t).length=(s+1)+(2*t+1)*2:=
 List.length_ofFn
private theorem keys_all(s t:ℕ) (i:KeyW s t):i∈keys s t:=
 List.mem_ofFn.mpr ⟨⟨kIx i,keyIndex_lt i⟩,keyAt_keyIndex i⟩
private theorem keys_nodup(s t:ℕ):(keys s t).Nodup:=by
 apply List.nodup_ofFn_ofInjective
 intro i j h
 apply Fin.ext
 rw[←keyIndex_keyAt s t i,←keyIndex_keyAt s t j,h]
private theorem keys_get(s t:ℕ)(i:KeyW s t):
  (keys s t)[kIx i]'(by rw[keys_length]; exact keyIndex_lt i)=i:=by
 simp only[keys,List.getElem_ofFn]
 exact keyAt_keyIndex i
private theorem keys_index(s t k:ℕ)(h:k<(keys s t).length):
  kIx ((keys s t)[k])=k:=by
 simp only[keys,List.getElem_ofFn]
 exact keyIndex_keyAt s t _
end Plan
namespace Plan
open BitsIn Net Lut
private structure Tpl(s:ℕ) where
 ctrl:Fin (s+1)→ExprB (Ctrl s)
 sym:Bool→ExprB (Cell s)
variable {s:ℕ}
private def fixed(M:Machine s):Tpl s:=⟨cForm M,sForm M⟩
private def node(T:Tpl s)(t z:ℕ)(r:KeyW s (t+1)→ℕ)
  (b:ℕ):KeyW s t→Code
 | .inl i=>ExprB.block (r∘cWire t) z b (T.ctrl i)
 | .inr (j,d)=>ExprB.block (pins z r∘sWire t j) z b (T.sym d)
private def bundle{J:Type} [DecidableEq J] (p:ℕ→J→Code)(b:ℕ):
  List J→Code×(J→ℕ)
 | []=>([],fun _=>0)
 | j::js=>
  let a:=p b j
  let rest:=bundle p (b+a.length) js
  (a++rest.1,fun k=>if k=j then b+a.length-1 else rest.2 k)
private def rows(T:Tpl s)(z:ℕ):
  (t:ℕ)→ℕ→(KeyW s t→ℕ)→Code
 | 0,b,r=>
  let a:=r (.inr (0,true))
  [(a,a),(b,b)]
 | t+1,b,r=>
  let w:=bundle (node T t z r) b (keys s t)
  w.1++rows T z t (b+w.1.length) w.2
private def circuit(T:Tpl s) (t n:ℕ):Code:=
 (n,n)::rows T n t (n+2) (pins n (@Fin.val n)∘inWire s t n)
private theorem node_ok(M:Machine s):
  ∀(t z b:ℕ) (r:KeyW s (t+1)→ℕ),
   z+1<b→(∀i,r i<b)→∀j:KeyW s t,
    let a:=node (fixed M) t z r b j
    Holds Prior b a∧b+a.length-1<b+a.length∧
     ∀v:ℕ→Fin 2,v z=0→v (z+1)=1→
      Holds (SatB v) b a→v (b+a.length-1)=layer M t (v∘r) j:=by
 intro t z b r hz hr j
 have hzero:z<b:=by omega
 rcases j with i | ⟨j,d⟩
 ·dsimp only[node,fixed]
  let f:=cForm M i
  rw[ExprB.block_length]
  refine ⟨ExprB.block_before _ _ _ _ hzero (fun k=>hr _),by omega,?_⟩
  intro v hv _ hc
  rw[show b+(f.cost+2)-1=b+f.cost+1 by omega]
  exact ExprB.block_value _ _ _ _ v hv hc
 ·dsimp only[node,fixed]
  let f:=sForm M d
  rw[ExprB.block_length]
  refine ⟨ExprB.block_before _ _ _ _ hzero (fun k=>pins_before hz hr _),by omega,?_⟩
  intro v hv ho hc
  rw[show b+(f.cost+2)-1=b+f.cost+1 by omega,
    ExprB.block_value _ _ _ _ v hv hc,layer]
  change ExprB.eval ((v∘pins z r)∘sWire t j) f=_
  rw[pins_eval z r v hv ho]
private theorem bundle_ok{J:Type} [DecidableEq J] (p:ℕ→J→Code)
  (z start:ℕ) (f:(ℕ→Fin 2)→J→Fin 2)
  (one:∀b,start≤b→∀j,let a:=p b j
   Holds Prior b a∧b+a.length-1<b+a.length∧
    ∀v:ℕ→Fin 2,v z=0→v (z+1)=1→
     Holds (SatB v) b a→v (b+a.length-1)=f v j)
  (js:List J) (b:ℕ) (hb:start≤b):
  let w:=bundle p b js
  Holds Prior b w.1∧
   (∀j∈js,w.2 j<b+w.1.length)∧∀v:ℕ→Fin 2,
    v z=0→v (z+1)=1→Holds (SatB v) b w.1→∀j∈js,v (w.2 j)=f v j:=by
 induction js generalizing b with
 | nil=>simp[bundle,Holds]
 | cons j js ih=>
  have step:=one b hb j
  have rest:=ih (b+(p b j).length) (by omega)
  dsimp only[bundle] at step rest ⊢
  obtain ⟨ba,ho,va⟩:=step
  obtain ⟨bc,hr,vc⟩:=rest
  refine ⟨(holdsCat _ _ _ _).mpr ⟨ba,bc⟩,?_,?_⟩
  ·intro k hk
   rw[length_append]
   split
   ·omega
   ·rename_i ne
    have:=hr k ((List.mem_cons.mp hk).resolve_left ne)
    omega
  ·intro v hz hu hv k hk
   obtain ⟨h₁,h₂⟩:=(holdsCat _ _ _ _).mp hv
   split
   ·rename_i eq
    subst k
    exact va v hz hu h₁
   ·rename_i ne
    exact vc v hz hu h₂ k ((List.mem_cons.mp hk).resolve_left ne)
end Plan
namespace Plan
open BitsIn Net Lut
variable {s:ℕ}
private theorem rows_ok(M:Machine s):
  ∀(t z b:ℕ) (r:KeyW s t→ℕ),z+1<b→(∀j,r j<b)→
   let c:=rows (fixed M) z t b r
   Holds Prior b c∧
    ∀v:ℕ→Fin 2,v z=0→v (z+1)=1→Holds (SatB v) b c→
     v (b+c.length-1)=runBits M t (v∘r):=by
 have one:=node_ok M
 intro t
 induction t with
 | zero=>
  intro z b r hz hr
  let a:=r (.inr (0,true))
  have ha:a<b:=hr _
  refine ⟨⟨⟨ha,ha⟩,⟨Nat.lt_succ_self _,Nat.lt_succ_self _⟩,trivial⟩,?_⟩
  intro v _ _ h
  have h₁:v b=1-v a*v a:=h.1
  have h₂:v (b+1)=1-v b*v b:=h.2.1
  change v (b+1)=v a
  rw[h₂,h₁]
  exact (by decide:∀x:Fin 2,1-(1-x*x)*(1-x*x)=x) _
 | succ t ih=>
  intro z b r hz hr
  let p:=node (fixed M) t z r
  let w:=bundle p b (keys s t)
  have hw:=bundle_ok p z b (fun v=>layer M t (v∘r))
   (fun b' hb'=>one t z b' r (by omega) (fun i=>lt_of_lt_of_le (hr i) hb'))
   (keys s t) b le_rfl
  obtain ⟨ba,hp,va⟩:=hw
  have ht:=ih z (b+w.1.length) w.2 (by omega) (fun i=>hp i (keys_all _ _ i))
  obtain ⟨bc,vc⟩:=ht
  let c:=rows (fixed M) z t (b+w.1.length) w.2
  dsimp only[rows]
  refine ⟨(holdsCat _ _ _ _).mpr ⟨ba,bc⟩,?_⟩
  ·intro v h₀ h₁ hv
   obtain ⟨hA,hC⟩:=(holdsCat _ b w.1 c).mp hv
   have he:v∘w.2=layer M t (v∘r):=
    funext fun j=>va v h₀ h₁ hA j (keys_all _ _ j)
   change v (b+(w.1++c).length-1)=_
   rw[length_append,←Nat.add_assoc,runBits,←he]
   exact vc v h₀ h₁ hC
private theorem circuit_ok(M:Machine s):
  ∀t n:ℕ,
   Spec M t n (circuit (fixed M) t n):=by
 have build:=rows_ok M
 intro t n
 let a:Fin n→ℕ:=Fin.val
 let r:=pins n a∘inWire s t n
 have hr:∀j,r j<n+2:=fun j=>pins_before (by omega)
  (fun i:Fin n=>show a i<n+2 from Nat.lt_trans i.isLt (by omega)) (inWire s t n j)
 let c:=rows (fixed M) n t (n+2) r
 obtain ⟨bc,vc⟩:=build t n (n+2) r (Nat.lt_succ_self _) hr
 change Spec M t n ((n,n)::c)
 refine ⟨⟨⟨Nat.lt_succ_self _,Nat.lt_succ_self _⟩,bc⟩,?_⟩
 intro v hz hv
 have hv1:v (n+1)=1-v n*v n:=hv.1
 have ho:v (n+1)=1:=by simp[hv1,hz]
 have hports:v∘r=readSrc (v∘a)∘inWire s t n:=by
  change (v∘pins n a)∘inWire s t n=_
  rw[pins_eval n a v hz ho]
 rw[length_cons,show n+(c.length+1)=n+2+c.length-1 by omega]
 exact (vc v hz ho hv.2).trans (congrArg (runBits M t) hports)
private def description(T:Tpl s) (c k n:ℕ):Word:=
 serial n (circuit T (c*(n+1)^k) n)
private def Generator:Prop:=
 ∀(s:ℕ) (M:Machine s) (c k:ℕ),
  PolyTransduces (fun n=>List.replicate n true) (description (fixed M) c k)
private theorem fromGen(g:Generator):UC:=by
 intro m M c k
 have h:=circuit_ok M
 exact ⟨fun n=>circuit (fixed M) (c*(n+1)^k) n,fun n=>h _ n,g m M c k⟩
end Plan
namespace Plan
open BitsIn Lut
variable {s t:ℕ}
private def cWid(T:Tpl s) (q:Fin (s+1)):ℕ:=(T.ctrl q).cost+2
private def sWid(T:Tpl s) (d:Bool):ℕ:=(T.sym d).cost+2
private def width(T:Tpl s):KeyW s t→ℕ
 | .inl q=>cWid T q
 | .inr (_,d)=>sWid T d
private theorem node_length(T:Tpl s)(t z b:ℕ)(r:KeyW s (t+1)→ℕ)
  (j:KeyW s t):(node T t z r b j).length=width T j:=by
 rcases j with q | ⟨i,d⟩ <;> simp only[node,ExprB.block_length,width,cWid,sWid]
private def cPre(T:Tpl s) (k:ℕ):ℕ:=
 ∑ i∈Finset.range k,if h:i<s+1 then cWid T ⟨i,h⟩ else 0
private def cCost(T:Tpl s):ℕ:=cPre T (s+1)
private def sCost(T:Tpl s):ℕ:=sWid T false+sWid T true
private def offset(T:Tpl s) (k:ℕ):ℕ:=
 if k≤s+1 then cPre T k
 else
  let u:=k-(s+1)
  cCost T+sCost T*(u / 2)+(if u % 2=1 then sWid T false else 0)
private theorem offset_zero(T:Tpl s):offset T 0=0:=by
 simp[offset,cPre]
private theorem offset_even(T:Tpl s)(j:ℕ):
  offset T (s+1+j*2)=cCost T+sCost T*j:=by
 cases j with
 | zero=>simp[offset,cCost]
 | succ j=>
  rw[offset,ite_eq_right (by omega:¬s+1+(j+1)*2≤s+1)]
  simp
private theorem offset_odd(T:Tpl s)(j:ℕ):
  offset T (s+1+j*2+1)=cCost T+sCost T*j+sWid T false:=by
 rw[offset,ite_eq_right (by omega:¬s+1+j*2+1≤s+1)]
 have hd:(s+1+j*2+1-(s+1))/2=j:=by omega
 have hm:(s+1+j*2+1-(s+1))%2=1:=by omega
 dsimp only
 rw[hd,ite_eq_left hm]
private theorem offset_step(T:Tpl s)(i:KeyW s t):
  offset T (kIx i+1)=offset T (kIx i)+width T i:=by
 rcases i with q | ⟨j,d⟩
 ·have hi:=q.isLt
  have hpre (k:ℕ) (hk:k≤s+1):offset T k=cPre T k:=by
   rw[offset,ite_eq_left hk]
  rw[kIx,width,hpre (q.val+1) hi,hpre q.val (le_of_lt hi)]
  simp only[cPre,Finset.sum_range_succ,dite_eq_left hi]
 ·cases d with
  | false=>
   simp only[kIx,width,Bool.false_eq_true,↓reduceIte,Nat.add_zero,
    offset_even,offset_odd]
  | true=>
   simp only[kIx,width,↓reduceIte,offset_odd]
   rw[show s+1+j.val*2+1+1=s+1+(j.val+1)*2 by omega,offset_even,Nat.mul_succ]
   unfold sCost
   omega
private theorem bundle_cursor{J:Type} [DecidableEq J] (p:ℕ→J→Code)
  (js:List J) (nd:js.Nodup) (f:ℕ→ℕ)
  (step:∀k (hk:k<js.length),f (k+1)=f k+(p (f k) js[k]).length):
  f 0+(bundle p (f 0) js).1.length=f js.length∧
  ∀k (hk:k<js.length),(bundle p (f 0) js).2 js[k]=f (k+1)-1:=by
 induction js generalizing f with
 | nil=>simp[bundle]
 | cons j js ih=>
  obtain ⟨hn,nd'⟩:=List.nodup_cons.mp nd
  have hs:f 0+(p (f 0) j).length=f 1:=(step 0 (by simp)).symm
  have tailStep (k:ℕ) (hk:k<js.length):
    f (k+1+1)=f (k+1)+(p (f (k+1)) js[k]).length:=
   step (k+1) (by simpa using hk)
  obtain ⟨hl,hw⟩:=ih nd' (fun k=>f (k+1)) tailStep
  constructor
  ·simp only[bundle,length_append,←Nat.add_assoc,hs,length_cons]
   exact hl
  ·intro k hk
   cases k with
   | zero=>simp[bundle,hs]
   | succ k=>
    have hk':k<js.length:=by simpa using hk
    have ne:js[k]≠j:=by
     intro eq
     exact hn (eq ▸ List.getElem_mem hk')
    simp only[List.getElem_cons_succ,bundle,hs,ite_eq_right ne]
    exact hw k hk'
private theorem bundle_layout(T:Tpl s)(t z b:ℕ)(r:KeyW s (t+1)→ℕ):
  let w:=bundle (node T t z r) b (keys s t)
  w.1.length=cCost T+sCost T*(2*t+1)∧
   ∀i:KeyW s t,w.2 i=b+offset T (kIx i)+width T i-1:=by
 let f:=fun k=>b+offset T k
 have step (k:ℕ) (hk:k<(keys s t).length):
   f (k+1)=f k+(node T t z r (f k) (keys s t)[k]).length:=by
  have h:=offset_step T ((keys s t)[k])
  rw[keys_index] at h
  dsimp only[f]
  rw[node_length,h,Nat.add_assoc]
 have full:=bundle_cursor (node T t z r) (keys s t) (keys_nodup s t) f step
 dsimp only[f] at full
 rw[offset_zero,Nat.add_zero] at full
 obtain ⟨hl,hw⟩:=full
 constructor
 ·rw[keys_length,offset_even] at hl
  exact Nat.add_left_cancel hl
 ·intro i
  have h:=hw (kIx i) (by rw[keys_length]; exact keyIndex_lt i)
  rw[keys_get,offset_step,←Nat.add_assoc] at h
  exact h
private theorem bundle_length(T:Tpl s)(t z b:ℕ)(r:KeyW s (t+1)→ℕ):
  (bundle (node T t z r) b (keys s t)).1.length=cCost T+sCost T*(2*t+1):=
 (bundle_layout T t z b r).1
private theorem bundle_ctrl(T:Tpl s)(t z b:ℕ)(r:KeyW s (t+1)→ℕ)
  (q:Fin (s+1)):
  (bundle (node T t z r) b (keys s t)).2 (.inl q)=
   b+cPre T q.val+cWid T q-1:=by
 rw[(bundle_layout T t z b r).2,kIx,width,offset,
  ite_eq_left (show q.val≤s+1 by omega)]
private theorem bundle_cell(T:Tpl s)(t z b:ℕ)(r:KeyW s (t+1)→ℕ)
  (j:Fin (2*t+1)) (d:Bool):
  (bundle (node T t z r) b (keys s t)).2 (.inr (j,d))=
   b+cCost T+sCost T*j.val+
    (if d then sCost T else sWid T false)-1:=by
 rw[(bundle_layout T t z b r).2,kIx,width]
 cases d with
 | false=>
  simp only[Bool.false_eq_true,↓reduceIte,Nat.add_zero,offset_even]
  omega
 | true=>
  simp only[↓reduceIte,offset_odd,sCost]
  omega
private theorem rows_length(T:Tpl s)(z t b:ℕ)(r:KeyW s t→ℕ):
  (rows T z t b r).length=2+cCost T*t+sCost T*t^2:=by
 induction t generalizing b with
 | zero=>simp[rows]
 | succ t ih=>
  rw[rows,length_append,ih,bundle_length]
  ring
private theorem circuit_length(T:Tpl s)(t n:ℕ):
  (circuit T t n).length=3+cCost T*t+sCost T*t^2:=by
 rw[circuit,length_cons,rows_length]
 omega
end Plan
namespace Plan
open BitsIn Lut Net
variable {s:ℕ}
private def remWork(T:Tpl s) (r:ℕ):ℕ:=cCost T*r+sCost T*r^2
private theorem workLeft_step(T:Tpl s)(r:ℕ):
  remWork T (r+1)=remWork T r+(cCost T+sCost T*(2*r+1)):=by
 unfold remWork
 ring
private theorem workLeft_mono(T:Tpl s){r t:ℕ}(h:r≤t):
  remWork T r≤remWork T t:=by
 unfold remWork
 exact Nat.add_le_add (Nat.mul_le_mul_left _ h)
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))
private def front(T:Tpl s) (n t r:ℕ):ℕ:=
 n+2+(remWork T t-remWork T r)
private theorem front_input(T:Tpl s) (n t:ℕ):front T n t t=n+2:=by
 simp[front]
private theorem front_step(T:Tpl s)(n t r:ℕ)(h:r+1≤t):
  front T n t (r+1)+(cCost T+sCost T*(2*r+1))=front T n t r:=by
 have hm:=workLeft_mono T h
 have hs:=workLeft_step T r
 unfold front
 omega
private def cAddr(T:Tpl s) (n t r:ℕ) (q:Fin (s+1)):ℕ:=
 if r=t then (if q.val=0 then n+1 else n)
 else front T n t (r+1)+cPre T q.val+cWid T q-1
private def sAddr(T:Tpl s) (n t r j:ℕ) (d:Bool):ℕ:=
 if r=t then
  if j<r then n
  else if j-r<n then (if d then j-r else n+1) else n
 else front T n t (r+1)+cCost T+sCost T*j+
  (if d then sCost T else sWid T false)-1
private def addr(T:Tpl s)(n t r:ℕ):KeyW s r→ℕ
 | .inl q=>cAddr T n t r q
 | .inr (j,d)=>sAddr T n t r j.val d
private theorem addr_input(T:Tpl s)(n t:ℕ):
  addr T n t t=pins n (@Fin.val n)∘inWire s t n:=by
 funext i
 rcases i with q | ⟨j,d⟩
 ·simp[addr,cAddr,inWire,pins]
 ·by_cases h:j.val<t
  ·simp[addr,sAddr,inWire,pins,h]
  ·by_cases he:j.val-t<n
   ·cases d <;> simp[addr,sAddr,inWire,pins,h,he]
   ·simp[addr,sAddr,inWire,pins,h,he]
private theorem addr_layer(T:Tpl s)(n t r:ℕ)(h:r+1≤t)
  (x:KeyW s (r+1)→ℕ):
  (bundle (node T r n x) (front T n t (r+1)) (keys s r)).2=addr T n t r:=by
 have hn:r≠t:=by omega
 funext i
 rcases i with q | ⟨j,d⟩
 ·rw[bundle_ctrl,addr,cAddr,ite_eq_right hn]
 ·rw[bundle_cell,addr,sAddr,ite_eq_right hn]
private theorem stream_bundle{J:Type} [DecidableEq J] (p:ℕ→J→Code)
  (js:List J) (a:J→ℕ) (f:ℕ→ℕ)
  (atKey:∀k (hk:k<js.length),a js[k]=f k)
  (step:∀k (hk:k<js.length),f (k+1)=f k+(p (f k) js[k]).length):
  stream (f 0) (bundle p (f 0) js).1=
   js.flatMap (fun j=>stream (a j) (p (a j) j)):=by
 induction js generalizing f with
 | nil=>rfl
 | cons j js ih=>
  have hj:a j=f 0:=atKey 0 (by simp)
  have hs:f 0+(p (f 0) j).length=f 1:=(step 0 (by simp)).symm
  have indexed (k:ℕ) (hk:k<js.length):a js[k]=f (k+1):=
   atKey (k+1) (by simpa using hk)
  have tailStep (k:ℕ) (hk:k<js.length):
    f (k+1+1)=f (k+1)+(p (f (k+1)) js[k]).length:=
   step (k+1) (by simpa using hk)
  have rest:=ih (fun k=>f (k+1)) indexed tailStep
  simp only[bundle,streamCat,hs,flatMap_cons,hj]
  rw[show f 1=f (0+1) by rfl,rest]
private def layerBytes(T:Tpl s) (n t r:ℕ):Word:=
 (keys s r).flatMap fun i=>
  let b:=front T n t (r+1)+offset T (kIx i)
  stream b (node T r n (addr T n t (r+1)) b i)
private theorem layerBytes_eq(T:Tpl s)(n t r:ℕ):
  stream (front T n t (r+1))
   (bundle (node T r n (addr T n t (r+1))) (front T n t (r+1)) (keys s r)).1=
  layerBytes T n t r:=by
 let b:=front T n t (r+1)
 let p:=node T r n (addr T n t (r+1))
 let f:=fun k=>b+offset T k
 let a:=fun i:KeyW s r=>f (kIx i)
 have hk (k:ℕ) (h:k<(keys s r).length):a (keys s r)[k]=f k:=by
  dsimp only[a]
  rw[keys_index]
 have hs (k:ℕ) (h:k<(keys s r).length):
   f (k+1)=f k+(p (f k) (keys s r)[k]).length:=by
  have hi:=offset_step T ((keys s r)[k])
  rw[keys_index] at hi
  dsimp only[f,p]
  rw[node_length,hi,Nat.add_assoc]
 have e:=stream_bundle p (keys s r) a f hk hs
 rw[show f 0=b by simp[f,offset_zero]] at e
 exact e
private def finalBytes(T:Tpl s) (n t:ℕ):Word:=
 let a:=sAddr T n t 0 0 true
 let b:=front T n t 0
 gateW b (a,a)++gateW (b+1) (b,b)
private theorem rows_direct(T:Tpl s)(n t r:ℕ)(h:r≤t):
  stream (front T n t r) (rows T n r (front T n t r) (addr T n t r))=
   (List.range r).reverse.flatMap (layerBytes T n t)++finalBytes T n t:=by
 induction r with
 | zero=>
  simp[rows,stream,finalBytes,addr]
 | succ r ih=>
  rw[rows,streamCat,layerBytes_eq,bundle_length,front_step T n t r h,
   addr_layer T n t r h,ih (by omega),List.range_succ,List.reverse_append]
  simp only[List.reverse_singleton,singleton_append,flatMap_cons,append_assoc]
private def headerBytes(T:Tpl s) (n t:ℕ):Word:=
 let g:=3+remWork T t
 field (g+1)++field (n+g)++field g++gateW (n+1) (n,n)
private def direct(T:Tpl s) (n t:ℕ):Word:=
 headerBytes T n t++(List.range t).reverse.flatMap (layerBytes T n t)++finalBytes T n t
private theorem serial_direct(T:Tpl s)(n t:ℕ):
  serial n (circuit T t n)=direct T n t:=by
 have h:=rows_direct T n t t le_rfl
 rw[front_input,addr_input] at h
 have count:(circuit T t n).length=3+remWork T t:=by
  rw[circuit_length,remWork,Nat.add_assoc]
 rw[serial,count,circuit,stream,h]
 simp only[direct,headerBytes,append_assoc]
private theorem description_direct(T:Tpl s)(c k n:ℕ):
  description T c k n=direct T n (c*(n+1)^k):=serial_direct T n _
end Plan
namespace Plan
open BitsIn Lut Net
variable {s:ℕ}
private def cPort(T:Tpl s)(n t r:ℕ):Ctrl s→ℕ
 | .inl q=>cAddr T n t (r+1) q
 | .inr d=>sAddr T n t (r+1) (r+1) d
private def sPort(T:Tpl s)(n t r j:ℕ):Cell s→ℕ
 | .inl i=>cPort T n t r i
 | .inr (.inl _)=>if j=r then n+1 else n
 | .inr (.inr (d,b))=>sAddr T n t (r+1) (j+d.val) b
private theorem controlPort_eq(T:Tpl s)(n t r:ℕ):
  cPort T n t r=addr T n t (r+1)∘cWire r:=by
 funext i
 cases i <;> rfl
private theorem symbolPort_eq(T:Tpl s)(n t r:ℕ)(j:Fin (2*r+1)):
  sPort T n t r j.val=pins n (addr T n t (r+1))∘sWire r j:=by
 funext i
 rcases i with (q | b) | u | ⟨d,b⟩
 ·rfl
 ·rfl
 ·simp[sPort,pins,sWire]
 ·rfl
private def numbered(T:Tpl s) (n t r k:ℕ):Word:=
 let b:=front T n t (r+1)+offset T k
 if h:k<s+1 then
  stream b (ExprB.block (cPort T n t r) n b (T.ctrl ⟨k,h⟩))
 else
  let u:=k-(s+1)
  stream b (ExprB.block (sPort T n t r (u / 2)) n b (T.sym (decide (u % 2=1))))
private theorem numbered_key(T:Tpl s)(n t r:ℕ)(i:KeyW s r):
  numbered T n t r (kIx i)=
   let b:=front T n t (r+1)+offset T (kIx i)
   stream b (node T r n (addr T n t (r+1)) b i):=by
 rcases i with q | ⟨j,d⟩
 ·simp only[numbered,kIx,dite_eq_left q.isLt,controlPort_eq,node]
 ·let k:=s+1+j.val*2+(if d then 1 else 0)
  have h:¬k<s+1:=by unfold k; omega
  have hj:(k-(s+1))/2=j.val:=by unfold k; split <;> omega
  have hd:decide ((k-(s+1))%2=1)=d:=by
   unfold k
   cases d <;> simp only[Bool.false_eq_true,↓reduceIte,decide_eq_false_iff_not,
    decide_eq_true_eq] <;> omega
  unfold k at h hj hd
  rw[kIx]
  simp only[numbered,dite_eq_right h,hj,hd,symbolPort_eq,node]
end Plan

namespace Lang
private abbrev Env:=List ℕ
private def read(i:ℕ) (v:Env):ℕ:=v[i]?.getD 0
private inductive Num:(Env→ℕ)→Prop
 | const (a:ℕ):Num (fun _=>a)
 | var (i:ℕ):Num (read i)
 | add {f g}:Num f→Num g→Num (fun v=>f v+g v)
 | sub {f g}:Num f→Num g→Num (fun v=>f v-g v)
 | mul {f g}:Num f→Num g→Num (fun v=>f v*g v)
 | cond {a b f g}:Num a→Num b→Num f→Num g→
   Num (fun v=>if a v<b v then f v else g v)
private inductive Print:(Env→Word)→Prop
 | fieldOf {f}:Num f→Print (fun v=>field (f v))
 | nil:Print (fun _=>[])
 | append {f g}:Print f→Print g→Print (fun v=>f v++g v)
 | loop {f g}:Num f→Print g→
   Print (fun v=>(List.range (f v)).reverse.flatMap (fun i=>g (i::v)))
end Lang
namespace Lang
open Lut Net
private theorem Num.pow{f} (hf:Num f) (k:ℕ):Num (fun v=>f v^k):=by
 induction k with
 | zero=>simpa using (Num.const 1)
 | succ k ih=>simp only[pow_succ]; exact ih.mul hf
private theorem Num.iteEq{a b f g}(ha:Num a)(hb:Num b)(hf:Num f)(hg:Num g):
  Num (fun v=>if a v=b v then f v else g v):=by
 convert Num.cond ha hb hg (Num.cond hb ha hg hf) using 1
 funext v
 split_ifs <;> first | rfl | omega
private theorem read_tail(i:ℕ) (v:Env):read i v.tail=read (i+1) v:=by
 cases v <;> rfl
private theorem Num.comp{f}(hf:Num f)(p:Env→Env)
  (hp:∀i,Num (fun v=>read i (p v))):Num (fun v=>f (p v)):=by
 induction hf with
 | const a=>exact Num.const a
 | var i=>exact hp i
 | add _ _ i j=>exact i.add j
 | mul _ _ i j=>exact i.mul j
 | sub _ _ i j=>exact i.sub j
 | cond _ _ _ _ i j k l=>exact Num.cond i j k l
private theorem Num.lift{f} (hf:Num f):Num (fun v=>f v.tail):=by
 apply hf.comp List.tail
 intro i
 simp only[read_tail]
 exact Num.var _
private theorem Print.comp{f}(hf:Print f)(p:Env→Env)
  (hp:∀i,Num (fun v=>read i (p v))):Print (fun v=>f (p v)):=by
 induction hf generalizing p with
 | fieldOf h=>exact Print.fieldOf (h.comp p hp)
 | nil=>exact Print.nil
 | append _ _ i j=>exact (i p hp).append (j p hp)
 | @loop f g h _ ih=>
  let q:=fun v:Env=>read 0 v::p v.tail
  have hq:∀i,Num (fun v=>read i (q v)):=by
   intro i
   cases i with
   | zero=>exact Num.var 0
   | succ i=>exact (hp i).lift
  exact Print.loop (h.comp p hp) (ih q hq)
private theorem flip_range(n:ℕ):
  (List.range n).reverse.map (fun i=>n-1-i)=List.range n:=by
 apply List.ext_getElem
 ·simp
 intro i hi hi'
 simp only[List.length_map,length_reverse,List.length_range] at hi hi'
 simp only[List.getElem_map,List.getElem_reverse,List.getElem_range,List.length_range]
 omega
private theorem Print.loopFwd{f g}(hf:Num f)(hg:Print g):
  Print (fun v=>(List.range (f v)).flatMap (fun i=>g (i::v))):=by
 let p:=fun v:Env=>(f v.tail-1-read 0 v)::v.tail
 have hp:∀i,Num (fun v=>read i (p v)):=by
  intro i
  cases i with
  | zero=>exact (hf.lift.sub (Num.const 1)).sub (Num.var 0)
  | succ i=>exact (Num.var i).lift
 convert Print.loop hf (hg.comp p hp) using 1
 funext v
 conv=>lhs; rw[←flip_range (f v),List.flatMap_map]
 rfl
private theorem Print.gate{b x y}(hb:Num b)(hx:Num x)(hy:Num y):
  Print (fun v=>gateW (b v) (x v,y v)):=
 (((Print.fieldOf (Num.const 0)).append (Print.fieldOf hx)).append
  (Print.fieldOf hy)).append (Print.fieldOf hb)
variable {I:Type}
private theorem Num.output(p:ExprB I){a:I→Env→ℕ} {z b}
  (ha:∀i,Num (a i)) (hz:Num z) (hb:Num b):
  Num (fun v=>ExprB.output (fun i=>a i v) (z v) (b v) p):=by
 cases p with
 | zero=>exact hz
 | key i=>exact ha i
 | nand p q=>exact (hb.add (.const p.cost)).add (.const q.cost)
private theorem Print.emit(p:ExprB I){a:I→Env→ℕ} {z b}
  (ha:∀i,Num (a i)) (hz:Num z) (hb:Num b):
  Print (fun v=>stream (b v) (ExprB.emit (fun i=>a i v) (z v) (b v) p)):=by
 induction p generalizing b with
 | zero=>exact Print.nil
 | key=>exact Print.nil
 | nand p q ip iq=>
  have hb':=hb.add (.const p.cost)
  simp only[ExprB.emit,streamCat,length_append,ExprB.emit_length,
   stream,append_nil]
  exact ((ip hb).append (iq hb')).append
   (Print.gate (hb.add (.const (p.cost+q.cost))) (Num.output p ha hz hb) (Num.output q ha hz hb'))
private theorem Print.stream_block(p:ExprB I){a:I→Env→ℕ} {z b}
  (ha:∀i,Num (a i)) (hz:Num z) (hb:Num b):
  Print (fun v=>stream (b v) (ExprB.block (fun i=>a i v) (z v) (b v) p)):=by
 have hj:=hb.add (.const p.cost)
 have ho:=Num.output p ha hz hb
 simp only[ExprB.block,streamCat,ExprB.emit_length,stream,append_nil]
 exact (Print.emit p ha hz hb).append ((Print.gate hj ho ho).append
  (Print.gate (hj.add (.const 1)) hj hj))
end Lang
namespace Lang
open Plan Lut Net BitsIn
variable {s:ℕ}
private def controlChunk(T:Tpl s) (n t r:ℕ) (q:Fin (s+1)):Word:=
 let b:=front T n t (r+1)+cPre T q.val
 stream b (ExprB.block (cPort T n t r) n b (T.ctrl q))
private def symbolChunk(T:Tpl s) (n t r j:ℕ) (d:Bool):Word:=
 let b:=front T n t (r+1)+
  (cCost T+sCost T*j+(if d then sWid T false else 0))
 stream b (ExprB.block (sPort T n t r j) n b (T.sym d))
private theorem numbered_control(T:Tpl s)(n t r:ℕ)(q:Fin (s+1)):
  numbered T n t r q.val=controlChunk T n t r q:=by
 have e:offset T q.val=cPre T q.val:=by
  rw[offset,ite_eq_left (show q.val≤s+1 by omega)]
 simp only[numbered,dite_eq_left q.isLt,e,controlChunk]
private theorem numbered_presence(T:Tpl s)(n t r j:ℕ):
  numbered T n t r (s+1+j*2)=symbolChunk T n t r j false:=by
 have hn:¬s+1+j*2<s+1:=by omega
 have hd:(s+1+j*2-(s+1))/2=j:=by omega
 have hb:decide ((s+1+j*2-(s+1))%2=1)=false:=by
  rw[decide_eq_false_iff_not]; omega
 simp only[numbered,dite_eq_right hn,hd,hb,offset_even,symbolChunk,
  Bool.false_eq_true,↓reduceIte,Nat.add_zero]
private theorem numbered_value(T:Tpl s)(n t r j:ℕ):
  numbered T n t r (s+1+j*2+1)=symbolChunk T n t r j true:=by
 have hn:¬s+1+j*2+1<s+1:=by omega
 have hd:(s+1+j*2+1-(s+1))/2=j:=by omega
 have hb:decide ((s+1+j*2+1-(s+1))%2=1)=true:=by
  rw[decide_eq_true_eq]; omega
 simp only[numbered,dite_eq_right hn,hd,hb,offset_odd,symbolChunk,↓reduceIte]
private theorem pair_range(m a:ℕ)(F:ℕ→Word):
  (List.range (m*2)).flatMap (fun k=>F (a+k))=
  (List.range m).flatMap (fun j=>F (a+j*2)++F (a+j*2+1)):=by
 induction m with
 | zero=>rfl
 | succ m ih=>
  rw[Nat.succ_mul,List.range_succ,List.range_succ,List.range_succ]
  simp only[List.flatMap_append,flatMap_cons,flatMap_nil,
   append_nil,ih,append_assoc,Nat.add_assoc]
private theorem layer_chunks(T:Tpl s)(n t r:ℕ):
  layerBytes T n t r=(List.finRange (s+1)).flatMap (controlChunk T n t r)++
   (List.range (2*r+1)).flatMap (fun j=>
    symbolChunk T n t r j false++symbolChunk T n t r j true):=by
 have index:(keys s r).map kIx=List.range ((s+1)+(2*r+1)*2):=by
  apply List.ext_getElem
  ·simp[keys_length]
  intro k hk hj
  simp only[List.getElem_map,keys_index,List.getElem_range]
 have states:(List.finRange (s+1)).map Fin.val=List.range (s+1):=by
  apply List.ext_getElem
  ·simp
  intro k hk hj
  simp
 have h:layerBytes T n t r=
   (List.range ((s+1)+(2*r+1)*2)).flatMap (numbered T n t r):=by
  rw[←index,List.flatMap_map]
  exact List.flatMap_congr fun i _=>(numbered_key T n t r i).symm
 rw[h,List.range_add,List.flatMap_append,List.flatMap_map,pair_range,
   ←states,List.flatMap_map]
 simp only[numbered_control,numbered_presence,numbered_value]
variable {n t r j:Env→ℕ}
private theorem num_work(T:Tpl s)(ht:Num t):
  Num (fun v=>remWork T (t v)):=
 ((Num.const (cCost T)).mul ht).add ((Num.const (sCost T)).mul (ht.pow 2))
private theorem num_front(T:Tpl s)(hn:Num n)(ht:Num t)(hr:Num r):
  Num (fun v=>front T (n v) (t v) (r v)):=
 (hn.add (.const 2)).add ((num_work T ht).sub (num_work T hr))
private theorem num_control(T:Tpl s)(hn:Num n)(ht:Num t)(hr:Num r)
  (q:Fin (s+1)):Num (fun v=>cAddr T (n v) (t v) (r v) q):=by
 have h₀:=Num.iteEq (Num.const q.val) (Num.const 0) (hn.add (.const 1)) hn
 have hb:=num_front T hn ht (hr.add (.const 1))
 exact Num.iteEq hr ht h₀
  (((hb.add (.const (cPre T q.val))).add (.const (cWid T q))).sub (.const 1))
private theorem num_tape(T:Tpl s)(hn:Num n)(ht:Num t)(hr:Num r)
  (hj:Num j) (d:Bool):Num (fun v=>sAddr T (n v) (t v) (r v) (j v) d):=by
 have h₀:Num (fun v=>if d then j v-r v else n v+1):=by
  cases d
  ·exact hn.add (.const 1)
  ·exact hj.sub hr
 have init:=Num.cond hj hr hn (Num.cond (hj.sub hr) hn h₀ hn)
 have hb:=num_front T hn ht (hr.add (.const 1))
 have base:=(hb.add (.const (cCost T))).add ((Num.const (sCost T)).mul hj)
 exact Num.iteEq hr ht init
  ((base.add (.const (if d then sCost T else sWid T false))).sub (.const 1))
private theorem num_controlPort(T:Tpl s)(hn:Num n)(ht:Num t)(hr:Num r)
  (i:Ctrl s):Num (fun v=>cPort T (n v) (t v) (r v) i):=by
 rcases i with q | d
 ·exact num_control T hn ht (hr.add (.const 1)) q
 ·exact num_tape T hn ht (hr.add (.const 1)) (hr.add (.const 1)) d
private theorem num_symbolPort(T:Tpl s)(hn:Num n)(ht:Num t)(hr:Num r)
  (hj:Num j) (i:Cell s):Num (fun v=>sPort T (n v) (t v) (r v) (j v) i):=by
 rcases i with q | u | ⟨d,b⟩
 ·exact num_controlPort T hn ht hr q
 ·exact Num.iteEq hj hr (hn.add (.const 1)) hn
 ·exact num_tape T hn ht (hr.add (.const 1)) (hj.add (.const d.val)) b
private theorem print_controlChunk(T:Tpl s)(hn:Num n)(ht:Num t)(hr:Num r)
  (q:Fin (s+1)):Print (fun v=>controlChunk T (n v) (t v) (r v) q):=by
 have hb:=(num_front T hn ht (hr.add (.const 1))).add (.const (cPre T q.val))
 exact Print.stream_block (T.ctrl q) (a:=fun i v=>cPort T (n v) (t v) (r v) i)
  (num_controlPort T hn ht hr) hn hb
private theorem print_symbolChunk(T:Tpl s)(hn:Num n)(ht:Num t)(hr:Num r)
  (hj:Num j) (d:Bool):
  Print (fun v=>symbolChunk T (n v) (t v) (r v) (j v) d):=by
 have hcell:=(Num.const (cCost T)).add ((Num.const (sCost T)).mul hj)
 have hb:=(num_front T hn ht (hr.add (.const 1))).add
  (hcell.add (.const (if d then sWid T false else 0)))
 exact Print.stream_block (T.sym d)
  (a:=fun i v=>sPort T (n v) (t v) (r v) (j v) i)
  (num_symbolPort T hn ht hr hj) hn hb
private theorem print_list{I:Type}(is:List I)(f:Env→I→Word)
  (h:∀i,Print (fun v=>f v i)):Print (fun v=>is.flatMap (f v)):=by
 induction is with
 | nil=>exact Print.nil
 | cons i is ih=>exact (h i).append ih
private theorem print_layer(T:Tpl s)(hn:Num n)(ht:Num t)(hr:Num r):
  Print (fun v=>layerBytes T (n v) (t v) (r v)):=by
 simp only[layer_chunks]
 have left:=print_list (List.finRange (s+1))
  (fun v=>controlChunk T (n v) (t v) (r v)) (print_controlChunk T hn ht hr)
 have pair:=print_symbolChunk T hn.lift ht.lift hr.lift (Num.var 0)
 have cells:=Print.loopFwd (((Num.const 2).mul hr).add (.const 1))
  ((pair false).append (pair true))
 exact left.append cells
private theorem print_header(T:Tpl s)(hn:Num n)(ht:Num t):
  Print (fun v=>headerBytes T (n v) (t v)):=by
 have hg:=(Num.const 3).add (num_work T ht)
 exact (((Print.fieldOf (hg.add (.const 1))).append (Print.fieldOf (hn.add hg))).append
  (Print.fieldOf hg)).append (Print.gate (hn.add (.const 1)) hn hn)
private theorem print_final(T:Tpl s)(hn:Num n)(ht:Num t):
  Print (fun v=>finalBytes T (n v) (t v)):=by
 have ha:=num_tape T hn ht (.const 0) (.const 0) true
 have hb:=num_front T hn ht (.const 0)
 exact (Print.gate hb ha ha).append (Print.gate (hb.add (.const 1)) hb hb)
private theorem print_direct(T:Tpl s)(hn:Num n)(ht:Num t):
  Print (fun v=>direct T (n v) (t v)):=by
 have body:=print_layer T hn.lift ht.lift (Num.var 0)
 exact ((print_header T hn ht).append (Print.loop ht body)).append (print_final T hn ht)
private theorem printDesc(T:Tpl s)(c k:ℕ):
  Print (fun v=>description T c k (read 0 v)):=by
 simp only[description_direct]
 exact print_direct T (Num.var 0) ((Num.const c).mul (((Num.var 0).add (.const 1)).pow k))
end Lang
namespace CB
private theorem bump(n c k:ℕ):n+c*(n+1)^k+1≤(c+1)*(n+1)^(k+1):=by
 have hp:1≤(n+1)^k:=Nat.one_le_pow _ _ (by omega)
 have h1:(n+1)^k≤(n+1)^(k+1):=by
  rw[pow_succ]
  exact Nat.le_mul_of_pos_right _ (by omega)
 have h2:n+1≤(n+1)^(k+1):=by
  rw[pow_succ]
  exact Nat.le_mul_of_pos_left _ hp
 have h3:=Nat.mul_le_mul_left c h1
 rw[Nat.add_mul,one_mul]
 omega
end CB

namespace BindTM
private abbrev Cfg(s:ℕ):=TM0.Cfg (Option Bool) (Fin (s+1))
private abbrev tick{s:ℕ} (M:Machine s) (v:Option (Cfg s)):=v.bind (TM0.step M)
private def inl{s:ℕ} (r:ℕ) (q:Fin (s+1)):Fin (s+r+1+1):=⟨q.val,by omega⟩
private def inr(s:ℕ) {r:ℕ} (q:Fin (r+1)):Fin (s+r+1+1):=⟨s+1+q.val,by omega⟩
private def liftC{a b:ℕ} (f:Fin (a+1)→Fin (b+1)) (z:Cfg a):Cfg b:=⟨f z.q,z.Tape⟩
private def join{s r:ℕ} (M:Machine s) (N:Machine r):Machine (s+r+1):=fun q a=>
 if h:q.val<s+1 then
  match M ⟨q.val,h⟩ a with
  | some (j,u)=>some (inl r j,u)
  | none=>some (inr s (0:Fin (r+1)),.write a)
 else (N ⟨q.val-(s+1),by omega⟩ a).map (fun ju=>(inr s ju.1,ju.2))
private theorem sim{a b:ℕ}(M:Machine a)(P:Machine b)(f:Fin (a+1)→Fin (b+1))
  (h:∀q c j u,M q c=some (j,u)→P (f q) c=some (f j,u))
  (x y:Cfg a) (k:ℕ) (he:(tick M)^[k] (some x)=some y):
  (tick P)^[k] (some (liftC f x))=some (liftC f y):=by
 induction k generalizing y with
 | zero=>
  simp only[Function.iterate_zero_apply,Option.some.injEq] at he ⊢
  rw[he]
 | succ k ih=>
  rw[Function.iterate_succ_apply'] at he ⊢
  cases hw:(tick M)^[k] (some x) with
  | none=>rw[hw] at he; change (none:Option (Cfg a))=some y at he; cases he
  | some z=>
   rw[hw] at he
   rw[ih z hw]
   change TM0.step M z=some y at he
   simp only[TM0.step,Option.map_eq_some_iff] at he
   rcases he with ⟨⟨j,u⟩,hh,rfl⟩
   change (P (f z.q) z.Tape.head).map _=_
   rw[h _ _ _ _ hh]
   cases u <;> rfl
private theorem left_sim{s r:ℕ}(M:Machine s)(N:Machine r) (q c j u)
  (h:M q c=some (j,u)):join M N (inl r q) c=some (inl r j,u):=by
 simp[join,inl,q.isLt,h]
private theorem right_step{s r:ℕ}(M:Machine s)(N:Machine r)(q:Fin (r+1)) (c):
  join M N (inr s q) c=(N q c).map (fun ju=>(inr s ju.1,ju.2)):=by
 have ha:¬(inr s q).val<s+1:=by simp only[inr]; omega
 simp only[join,dite_eq_right ha]
 have hq:(⟨(inr s q).val-(s+1),by simp only[inr]; omega⟩:Fin (r+1))=q:=by
  apply Fin.ext
  simp only[inr]
  omega
 rw[hq]
private def Clean{s:ℕ} (M:Machine s) (x y:Word) (t:ℕ):Prop:=
 ∃(k:ℕ) (z:Cfg s),k≤t∧(tick M)^[k] (some (TM0.init (x.map some)))=some z∧
  TM0.step M z=none∧z.Tape=Tape.mk₁ (y.map some)
private theorem transport{s r:ℕ}(M:Machine s)(N:Machine r)(x y:Word)(i j t l:ℕ)
  (h:Clean M x y i) (v:Cfg r) (hl:l≤j)
  (hr:(tick N)^[l] (some (TM0.init (y.map some)))=some v)
  (hn:TM0.step N v=none) (ht:j+(i+1)≤t):
  ∃k,k≤t∧(tick (join M N))^[k] (some (TM0.init (x.map some)))=
   some (liftC (inr s) v)∧TM0.step (join M N) (liftC (inr s) v)=none:=by
 obtain ⟨k,u,hk,he,hh,hy⟩:=h
 have h1:=sim M (join M N) (inl r) (left_sim M N) _ _ _ he
 have h2:tick (join M N) (some (liftC (inl r) u))=
   some (liftC (inr s) (TM0.init (y.map some):Cfg r)):=by
  have hu:M u.q u.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hh
  have hw:join M N (inl r u.q) u.Tape.head=
    some (inr s (0:Fin (r+1)),.write u.Tape.head):=by
   simp[join,inl,u.q.isLt,hu]
  change (join M N (inl r u.q) u.Tape.head).map _=_
  rw[hw]
  change some (⟨inr s (0:Fin (r+1)),u.Tape.write u.Tape.head⟩:Cfg (s+r+1))=_
  rw[Tape.write_self,hy]
  rfl
 have h3:=sim N (join M N) (inr s) (by
  intro q c a d hstep
  rw[right_step,hstep]
  rfl) (TM0.init (y.map some)) v l hr
 have htime:l+(k+1)≤t:=by omega
 refine ⟨l+(k+1),htime,?_,?_⟩
 ·change (tick (join M N))^[l+(k+1)] (some (liftC (inl r) (TM0.init (x.map some):Cfg s)))=_
  rw[Function.iterate_add_apply,Function.iterate_succ_apply' _ k,h1,h2,h3]
 ·have hnv:N v.q v.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hn
  change (join M N (inr s v.q) v.Tape.head).map _=none
  rw[right_step,hnv]
  rfl
private theorem bind_clean{s r:ℕ}(M:Machine s)(N:Machine r)(x y z:Word)(i j t:ℕ)
  (h:Clean M x y i) (g:Clean N y z j) (ht:j+(i+1)≤t):
  Clean (join M N) x z t:=by
 obtain ⟨l,v,hl,hr,hn,hz⟩:=g
 obtain ⟨k,hk,he,hh⟩:=transport M N x y i j t l h v hl hr hn ht
 exact ⟨k,liftC (inr s) v,hk,he,hh,hz⟩
private def PC{ι:Type} (x y:ι→Word):Prop:=
 ∃(s:ℕ) (M:Machine s) (a p:ℕ),∀i,Clean M (x i) (y i) (a*((x i).length+1)^p)
private theorem forget{s:ℕ}{M:Machine s}{x y:Word}{t:ℕ}(h:Clean M x y t):
  OutputsWithin M x y t:=by
 obtain ⟨k,u,hk,he,hh,hy⟩:=h
 refine ⟨u,⟨⟨⟨k,he⟩,hk⟩⟩,hh,?_⟩
 rw[hy]
 exact Tape.mk'_right₀ _ _
private theorem clock{s:ℕ}{M:Machine s}{x y:Word}(a p b q:ℕ)
  (h:Clean M x y (a*(x.length+1)^p)):
  b*(y.length+1)^q+(a*(x.length+1)^p+1)≤
   ((a+1)+b*(a+1)^q)*(x.length+1)^(p+(p+1)*q):=by
 let u:=x.length+1
 have hu:1≤u:=Nat.succ_pos _
 have ha:y.length+1≤(a+1)*u^(p+1):=
  le_trans (Nat.succ_le_succ (SizeBd.output_bound M _ _ _ (forget h)))
   (CB.bump _ a p)
 have hM:a*u^p+1≤(a+1)*u^(p+(p+1)*q):=by
  calc
   _≤(a+1)*u^p:=by
    rw[Nat.add_mul,one_mul]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ hu) _
   _≤_:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (Nat.le_add_right _ _))
 have hN:b*(y.length+1)^q≤(b*(a+1)^q)*u^(p+(p+1)*q):=by
  calc
   _≤b*((a+1)*u^(p+1))^q:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
   _=(b*(a+1)^q)*u^((p+1)*q):=by rw[mul_pow,pow_mul,mul_assoc]
   _≤_:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (Nat.le_add_left _ _))
 rw[Nat.add_mul,Nat.add_comm _ (a*_+1)]
 exact Nat.add_le_add hM hN
private theorem seqC{ι:Type}{x y z:ι→Word}(h:PC x y)(g:PC y z):
  PC x z:=by
 obtain ⟨s,M,a,p,run⟩:=h
 obtain ⟨r,N,b,q,run'⟩:=g
 refine ⟨s+r+1,join M N,(a+1)+b*(a+1)^q,p+(p+1)*q,fun i=>?_⟩
 exact bind_clean M N _ _ _ _ _ _ (run i) (run' i) (clock a p b q (run i))
end BindTM
namespace UnaryGenerator
private abbrev Store:=Tape (Option Bool)
private def right(l r:Word):Store:=Tape.mk₂ (l.map some) (r.map some)
private def left(l r:Word):Store:=
 ⟨(ListBlank.mk (l.map some)).head,(ListBlank.mk (l.map some)).tail,ListBlank.mk (r.map some)⟩
private theorem turn_left(l r:Word):(right l r).move .left=left l r:=by
 simp only[right,left,Tape.mk₂,Tape.move,Tape.mk',ListBlank.cons_head_tail]
private theorem turn_right(l r:Word):(left l r).move .right=right l r:=by
 rw[←turn_left,Tape.move_left_right]
end UnaryGenerator

namespace Reg
open BindTM
open UnaryGenerator (right left turn_left turn_right)
variable {s:ℕ}
private def R(q:Fin (s+1)) (l r:Word):Cfg s:=⟨q,right l r⟩
private def L(q:Fin (s+1)) (l r:Word):Cfg s:=⟨q,left l r⟩
private def run(M:Machine s) (x y:Cfg s) (k:ℕ):Prop:=
 (tick M)^[k] (some x)=some y
private theorem chain{M:Machine s}{x y z:Cfg s}{i j:ℕ}
  (f:run M x y i) (g:run M y z j):run M x z (i+j):=by
 unfold run at*
 rw[Nat.add_comm,Function.iterate_add_apply,f,g]
private theorem moveL{M:Machine s}{q q':Fin (s+1)}(l r:Word)
  (h:M q (right l r).head=some (q',.move .left)):
  run M (R q l r) (L q' l r) 1:=by
 change (M q (right l r).head).map _=_
 rw[h]
 change some (⟨q',(right l r).move .left⟩:Cfg s)=_
 rw[turn_left]
 rfl
private theorem moveR{M:Machine s}{q q':Fin (s+1)}(l r:Word)
  (h:M q (left l r).head=some (q',.move .right)):
  run M (L q l r) (R q' l r) 1:=by
 change (M q (left l r).head).map _=_
 rw[h]
 change some (⟨q',(left l r).move .right⟩:Cfg s)=_
 rw[turn_right]
 rfl
private def embed(i:ℕ) (q:Fin (s+1)):Fin (i+s+1):=⟨i+q.val,by omega⟩
private def seek(i:ℕ) (M:Machine s):Machine (i+s):=fun q a=>
 if h:q.val< i then
  if a=some false then some (⟨q.val+1,by omega⟩,.move .right)
  else some (q,.move .right)
 else (M ⟨q.val-i,by omega⟩ a).map (fun p=>(embed i p.1,p.2))
private theorem seek_step(i:ℕ)(M:Machine s)(q:Fin (s+1))(a:Option Bool):
  seek i M (embed i q) a=(M q a).map (fun p=>(embed i p.1,p.2)):=by
 have h:¬(embed i q).val< i:=by simp only[embed]; omega
 simp only[seek,dite_eq_right h]
 have e:(⟨(embed i q).val-i,by simp only[embed]; omega⟩:Fin (s+1))=q:=by
  apply Fin.ext
  simp only[embed]
  omega
 rw[e]
private def cntAt(s i j:ℕ) (h:j≤ i):Fin (i+s+1):=⟨j,by omega⟩
private theorem cross(M:Machine s)(i j:ℕ)(hj:j< i)(n:ℕ)(l r:Word):
  run (seek i M) (R (cntAt s i j hj.le) l (field n++r))
   (R (cntAt s i (j+1) hj) ((field n).reverse++l) r) (field n).length:=by
 induction n generalizing l with
 | zero=>
  have hs:seek i M (cntAt s i j hj.le) (some false)=
    some (cntAt s i (j+1) hj,.move .right):=by
   simp[seek,cntAt,hj]
  change (seek i M (cntAt s i j hj.le) (some false)).map _=_
  rw[hs]
  rfl
 | succ n ih=>
  have hs:seek i M (cntAt s i j hj.le) (some true)=
    some (cntAt s i j hj.le,.move .right):=by
   simp[seek,cntAt,hj]
  have h:run (seek i M)
    (R (cntAt s i j hj.le) l (true::(field n++r)))
    (R (cntAt s i j hj.le) (true::l) (field n++r)) 1:=by
   change (seek i M (cntAt s i j hj.le) (some true)).map _=_
   rw[hs]
   rfl
  have he:field (n+1)=true::field n:=by rw[field,List.replicate_succ]; rfl
  rw[he,cons_append,List.reverse_cons,append_assoc,
   singleton_append,length_cons,Nat.add_comm (field n).length 1]
  exact chain h (ih (true::l))
private theorem seek_fields(M:Machine s)(i:ℕ)(xs:List ℕ)(j:ℕ)
  (hj:j+xs.length=i) (l r:Word):
  run (seek i M)
   (R (cntAt s i j (by omega)) l (xs.flatMap field++r))
   (R (embed i (0:Fin (s+1))) ((xs.flatMap field).reverse++l) r)
   (xs.flatMap field).length:=by
 induction xs generalizing j l with
 | nil=>
  simp only[List.length_nil,Nat.add_zero] at hj
  subst j
  rfl
 | cons n xs ih=>
  rw[length_cons] at hj
  have h₁:=cross M i j (by omega) n l (xs.flatMap field++r)
  have h₂:=ih (j+1) (by omega) ((field n).reverse++l)
  rw[flatMap_cons,append_assoc,List.reverse_append,
   append_assoc,length_append]
  exact chain h₁ h₂
private theorem seek_clean(i:ℕ)(M:Machine s)(xs:List ℕ)(hx:xs.length=i)
  (r y:Word) (t k:ℕ) (z:Cfg s)
  (h:run M (R 0 (xs.flatMap field).reverse r) z k)
  (hh:TM0.step M z=none) (hy:z.Tape=Tape.mk₁ (y.map some))
  (ht:(xs.flatMap field).length+k≤t):
  Clean (seek i M) (xs.flatMap field++r) y t:=by
 have h₀:=seek_fields M i xs 0 (by omega) [] r
 rw[append_nil] at h₀
 have h₁:=sim M (seek i M) (embed i) (by
  intro q a j u hu
  rw[seek_step,hu]
  rfl) _ _ _ h
 have h₂:run (seek i M)
   (R (embed i (0:Fin (s+1))) (xs.flatMap field).reverse r) (liftC (embed i) z) k:=h₁
 refine ⟨_,liftC (embed i) z,ht,chain h₀ h₂,?_,hy⟩
 have hn:M z.q z.Tape.head=none:=by
  simpa only[TM0.step,Option.map_eq_none_iff] using hh
 change (seek i M (embed i z.q) z.Tape.head).map _=none
 rw[seek_step,hn]
 rfl
end Reg
namespace Reg
open BindTM
private def carry(b:Bool):Fin 6:=if b then 2 else 1
private def relay(b:Bool):Fin 6:=if b then 4 else 3
private def push(b:Bool):Machine 5:=fun q a=>
 match q.val with
 | 0=>some (carry b,.move .left)
 | 1=>some (match a with | none=>5 | some d=>relay d,.write (some false))
 | 2=>some (match a with | none=>5 | some d=>relay d,.write (some true))
 | 3=>some (1,.move .left)
 | 4=>some (2,.move .left)
 | _=>none
private theorem carry_run(b d:Bool)(l r:Word):
  run (push b) (L (carry d) l r) (R 5 [] (l.reverse++d::r)) (2*l.length+1):=by
 induction l generalizing d r with
 | nil=>cases d <;> rfl
 | cons a l ih=>
  have h:run (push b) (L (carry d) (a::l) r) (L (carry a) l (d::r)) 2:=by
   cases a <;> cases d <;> rfl
  rw[List.reverse_cons,append_assoc,singleton_append,length_cons,
   show 2*(l.length+1)+1=2+(2*l.length+1) by omega]
  exact chain h (ih a (d::r))
private theorem push_run(b:Bool)(p r:Word):
  run (push b) (R 0 p.reverse r) (R 5 [] (p++b::r)) (2*p.length+2):=by
 have h:run (push b) (R 0 p.reverse r) (L (carry b) p.reverse r) 1:=
  moveL _ _ rfl
 have h':=carry_run b b p.reverse r
 rw[List.reverse_reverse,length_reverse] at h'
 rw[show 2*p.length+2=1+(2*p.length+1) by omega]
 exact chain h h'
private def pop(keepZero:Bool):Machine 9:=fun q a=>
 match q.val with
 | 0=>if keepZero && decide (a=some false) then some (9,.move .left)
     else some (1,.move .left)
 | 1=>
  match a with
  | none=>some (5,.move .right)
  | some d=>some (if d then 3 else 2,.move .right)
 | 2=>some (4,.write (some false))
 | 3=>some (4,.write (some true))
 | 4=>some (8,.move .left)
 | 5=>some (6,.write none)
 | 6=>some (7,.move .right)
 | 8=>some (1,.move .left)
 | 9=>if a.isSome then some (9,.move .left) else some (7,.move .right)
 | _=>none
private theorem pull(z b:Bool)(l r:Word):
  run (pop z) (R 8 l (b::r)) (R 7 [] (l.reverse++r)) (4*l.length+4):=by
 induction l generalizing b r with
 | nil=>
  have he:ListBlank.mk [none]=ListBlank.mk ([]:List (Option Bool)):=
   Quotient.sound (show BlankRel [none] ([]:List (Option Bool)) from Or.inr ⟨1,rfl⟩)
  have h₀:run (pop z) (R 8 [] (b::r)) (L 1 [] (b::r)) 1:=moveL _ _ rfl
  have h₁:run (pop z) (L 1 [] (b::r)) (R 5 [] (b::r)) 1:=moveR _ _ rfl
  have h₂:run (pop z) (R 5 [] (b::r)) (R 7 [] r) 2:=by
   change some (⟨7,Tape.mk' (ListBlank.mk [none]) (ListBlank.mk (r.map some))⟩:Cfg 9)=_
   rw[he]
   rfl
  exact chain (i:=2) (j:=2) (chain (i:=1) (j:=1) h₀ h₁) h₂
 | cons a l ih=>
  have h:run (pop z) (R 8 (a::l) (b::r)) (R 8 l (a::a::r)) 4:=by
   cases a <;> rfl
  rw[List.reverse_cons,append_assoc,singleton_append,length_cons,
   show 4*(l.length+1)+4=4+(4*l.length+4) by omega]
  exact chain h (ih a (a::r))
private theorem pop_run(z b:Bool)(p r:Word)(h:z=false∨b=true):
  run (pop z) (R 0 p.reverse (b::r)) (R 7 [] (p++r)) (4*p.length+4):=by
 have e:tick (pop z) (some (R 0 p.reverse (b::r)))=
   tick (pop z) (some (R 8 p.reverse (b::r))):=by
  rcases h with rfl | rfl
  ·rfl
  ·cases z <;> rfl
 have hr:=pull z b p.reverse r
 rw[List.reverse_reverse,length_reverse] at hr
 unfold run at hr ⊢
 rw[Function.iterate_succ_apply] at hr ⊢
 rw[e,hr]
private theorem back(l r:Word):
  run (pop true) (L 9 l r) (R 7 [] (l.reverse++r)) (l.length+1):=by
 induction l generalizing r with
 | nil=>exact moveR _ _ rfl
 | cons b l ih=>
  have h:run (pop true) (L 9 (b::l) r) (L 9 l (b::r)) 1:=rfl
  rw[List.reverse_cons,append_assoc,singleton_append,
   length_cons,show l.length+1+1=1+(l.length+1) by omega]
  exact chain h (ih (b::r))
private theorem keep_run(p r:Word):
  run (pop true) (R 0 p.reverse (false::r)) (R 7 [] (p++false::r)) (p.length+2):=by
 have h:run (pop true) (R 0 p.reverse (false::r)) (L 9 p.reverse (false::r)) 1:=
  moveL _ _ rfl
 have h':=back p.reverse (false::r)
 rw[List.reverse_reverse,length_reverse] at h'
 rw[show p.length+2=1+(p.length+1) by omega]
 exact chain h h'
end Reg
namespace Reg
open BindTM
private theorem insert_clean(i:ℕ)(xs:List ℕ)(hx:xs.length=i)(b:Bool)(r:Word):
  Clean (seek i (push b)) (xs.flatMap field++r) (xs.flatMap field++b::r)
   (3*((xs.flatMap field++r).length+1)^1):=by
 refine seek_clean i (push b) xs hx r _ _ _ _ (push_run b (xs.flatMap field) r) rfl rfl ?_
 rw[pow_one,length_append]
 omega
private theorem delete_clean(i:ℕ)(xs:List ℕ)(hx:xs.length=i)(b:Bool)(r:Word):
  Clean (seek i (pop false)) (xs.flatMap field++b::r) (xs.flatMap field++r)
   (5*((xs.flatMap field++b::r).length+1)^1):=by
 refine seek_clean i (pop false) xs hx (b::r) _ _ _ _
  (pop_run false b (xs.flatMap field) r (Or.inl rfl)) rfl rfl ?_
 rw[pow_one,length_append]
 omega
private theorem dec_clean(i:ℕ)(xs:List ℕ)(hx:xs.length=i)(m:ℕ)(r:Word):
  Clean (seek i (pop true)) (xs.flatMap field++(field m++r))
   (xs.flatMap field++(field (m-1)++r))
   (5*((xs.flatMap field++(field m++r)).length+1)^1):=by
 rw[pow_one,length_append]
 cases m with
 | zero=>
  refine seek_clean i (pop true) xs hx (false::r) _ _ _ _
   (keep_run (xs.flatMap field) r) rfl rfl ?_
  omega
 | succ m=>
  have he:field (m+1)=true::field m:=by rw[field,List.replicate_succ]; rfl
  rw[he,cons_append,Nat.add_sub_cancel]
  refine seek_clean i (pop true) xs hx (true::(field m++r)) _ _ _ _
   (pop_run true true (xs.flatMap field) (field m++r) (Or.inr rfl)) rfl rfl ?_
  omega
variable {ι:Type}
private theorem insAt(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (b:Bool) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++r j)
   (fun j=>(xs j).flatMap field++b::r j):=
 ⟨i+5,seek i (push b),3,1,fun j=>insert_clean i (xs j) (hx j) b (r j)⟩
private theorem delAt(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (b:ι→Bool) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++b j::r j)
   (fun j=>(xs j).flatMap field++r j):=
 ⟨i+9,seek i (pop false),5,1,fun j=>delete_clean i (xs j) (hx j) (b j) (r j)⟩
private theorem incr(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++(field (m j)++r j))
   (fun j=>(xs j).flatMap field++(field (m j+1)++r j)):=by
 simpa only[field,List.replicate_succ,cons_append] using
  insAt i xs hx true (fun j=>field (m j)++r j)
private theorem decr(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++(field (m j)++r j))
   (fun j=>(xs j).flatMap field++(field (m j-1)++r j)):=
 ⟨i+9,seek i (pop true),5,1,fun j=>dec_clean i (xs j) (hx j) (m j) (r j)⟩
end Reg
namespace LoopTM
open BindTM
private def loop{s:ℕ} (M:Machine s):Machine (s+1):=fun q a=>
 Fin.cases
  (if a=some true then some ((0:Fin (s+1)).succ,.write a) else none)
  (fun r=>
   match M r a with
   | some (j,u)=>some (j.succ,u)
   | none=>some (0,.write a)) q
private def start(s:ℕ) (x:Word):Cfg (s+1):=TM0.init (x.map some)
private theorem guard_false{s:ℕ}(M:Machine s)(x:Word)(h:x.head?≠some true):
  TM0.step (loop M) (start s x)=none:=by
 cases x with
 | nil=>rfl
 | cons b x=>
  cases b with
  | false=>rfl
  | true=>exact (h rfl).elim
private theorem enter{s:ℕ}(M:Machine s)(x:Word)(h:x.head?=some true):
  tick (loop M) (some (start s x))=
   some (liftC Fin.succ (TM0.init (x.map some):Cfg s)):=by
 cases x with
 | nil=>cases h
 | cons b x=>
  cases b with
  | false=>cases h
  | true=>rfl
private theorem same_step{s:ℕ}(M:Machine s) (q a j u)(h:M q a=some (j,u)):
  loop M q.succ a=some (j.succ,u):=by
 simp[loop,h]
private theorem return_to_guard{s:ℕ}(M:Machine s)(z:Cfg s)(y:Word)
  (hh:TM0.step M z=none) (hy:z.Tape=Tape.mk₁ (y.map some)):
  tick (loop M) (some (liftC Fin.succ z))=some (start s y):=by
 have hm:M z.q z.Tape.head=none:=by
  simpa only[TM0.step,Option.map_eq_none_iff] using hh
 have h:loop M z.q.succ z.Tape.head=some (0,.write z.Tape.head):=by
  simp[loop,hm]
 change (loop M z.q.succ z.Tape.head).map _=_
 rw[h]
 change some (⟨0,z.Tape.write z.Tape.head⟩:Cfg (s+1))=_
 rw[Tape.write_self,hy]
 rfl
private theorem one_round{s:ℕ}(M:Machine s)(x y:Word)(t:ℕ)
  (go:x.head?=some true) (body:Clean M x y t):
  ∃k,k≤t∧(tick (loop M))^[k+2] (some (start s x))=some (start s y):=by
 obtain ⟨k,z,hk,he,hh,hy⟩:=body
 have run:=sim M (loop M) Fin.succ (same_step M) (TM0.init (x.map some)) z k he
 refine ⟨k,hk,?_⟩
 rw[Function.iterate_succ_apply',Function.iterate_succ_apply _ k,
  enter M x go,run,return_to_guard M z y hh hy]
private theorem traverse{s:ℕ}(M:Machine s)(x:ℕ→Word)(t:ℕ→ℕ)(k:ℕ)
  (go:∀i<k,(x i).head?=some true)
  (body:∀i<k,Clean M (x i) (x (i+1)) (t i)):
  ∃m,m≤∑ i∈Finset.range k,(t i+2)∧
   (tick (loop M))^[m] (some (start s (x 0)))=some (start s (x k)):=by
 induction k with
 | zero=>exact ⟨0,Nat.zero_le _,rfl⟩
 | succ k ih=>
  obtain ⟨m,hm,run⟩:=ih (fun i hi=>go i (by omega)) (fun i hi=>body i (by omega))
  obtain ⟨l,hl,r⟩:=one_round M (x k) (x (k+1)) (t k) (go k (by omega)) (body k (by omega))
  refine ⟨l+2+m,?_,?_⟩
  ·rw[Finset.sum_range_succ]
   omega
  ·rw[Function.iterate_add_apply,run,r]
private theorem trajectory_sum{s:ℕ}(M:Machine s)(x:ℕ→Word)(t:ℕ→ℕ)(k:ℕ)
  (go:∀i<k,(x i).head?=some true)
  (stop:(x k).head?≠some true)
  (body:∀i<k,Clean M (x i) (x (i+1)) (t i)):
  Clean (loop M) (x 0) (x k) (∑ i∈Finset.range k,(t i+2)):=by
 obtain ⟨m,hm,run⟩:=traverse M x t k go body
 exact ⟨m,start s (x k),hm,run,guard_false M (x k) stop,rfl⟩
private theorem trajectory{s:ℕ}(M:Machine s)(x:ℕ→Word)(k t:ℕ)
  (go:∀i<k,(x i).head?=some true)
  (stop:(x k).head?≠some true)
  (body:∀i<k,Clean M (x i) (x (i+1)) t):
  Clean (loop M) (x 0) (x k) (k*(t+2)):=by
 simpa only[Finset.sum_const,Finset.card_range,smul_eq_mul]
  using trajectory_sum M x (fun _=>t) k go stop body
private theorem monoC{s:ℕ}{M:Machine s}{x y:Word}{t t':ℕ}
  (h:Clean M x y t) (ht:t≤t'):Clean M x y t':=by
 obtain ⟨k,z,hk,he,hh,hy⟩:=h
 exact ⟨k,z,le_trans hk ht,he,hh,hy⟩
private theorem poly_trajectory{ι:Type}{s:ℕ}(M:Machine s)(x:ι→ℕ→Word)
  (k:ι→ℕ) (c d a p:ℕ)
  (go:∀i,∀j<k i,(x i j).head?=some true)
  (stop:∀i,(x i (k i)).head?≠some true)
  (count:∀i,k i≤c*((x i 0).length+1)^d)
  (body:∀i,∀j<k i,Clean M (x i j) (x i (j+1)) (a*((x i 0).length+1)^p)):
  PC (fun i=>x i 0) (fun i=>x i (k i)):=by
 refine ⟨s+1,loop M,c*(a+2),d+p,fun i=>?_⟩
 apply monoC (trajectory M (x i) (k i) _ (go i) (stop i) (body i))
 let n:=(x i 0).length+1
 have hp:1≤n^p:=Nat.one_le_pow _ _ (Nat.succ_pos _)
 have ht:a*n^p+2≤(a+2)*n^p:=by rw[Nat.add_mul]; omega
 calc
  _≤c*n^d*((a+2)*n^p):=Nat.mul_le_mul (count i) ht
  _=c*(a+2)*n^(d+p):=by rw[pow_add]; ring
private abbrev Edge{ι:Type} (k:ι→ℕ):={e:ι×ℕ // e.2<k e.1}
private theorem iteratePC{ι:Type}(x:ι→ℕ→Word)(k:ι→ℕ)
  (go:∀i,∀j<k i,(x i j).head?=some true)
  (stop:∀i,(x i (k i)).head?≠some true)
  (count:∃c d:ℕ,∀i,k i≤c*((x i 0).length+1)^d)
  (width:∃b q:ℕ,∀i,∀j<k i,(x i j).length+1≤b*((x i 0).length+1)^q)
  (body:PC (fun e:Edge k=>x e.val.1 e.val.2)
    (fun e:Edge k=>x e.val.1 (e.val.2+1))):
  PC (fun i=>x i 0) (fun i=>x i (k i)):=by
 obtain ⟨c,d,hcount⟩:=count
 obtain ⟨b,q,hwidth⟩:=width
 obtain ⟨s,M,a,p,hrun⟩:=body
 apply poly_trajectory M x k c d (a*b^p) (q*p) go stop hcount
 intro i j hj
 apply monoC (hrun ⟨(i,j),hj⟩)
 calc
  _≤a*(b*((x i 0).length+1)^q)^p:=
   Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hwidth i j hj) p)
  _=a*b^p*((x i 0).length+1)^(q*p):=by rw[mul_pow,pow_mul,mul_assoc]
end LoopTM
namespace CondTM
open BindTM
private def yes{s:ℕ} (r:ℕ) (q:Fin (s+1)):Fin (s+r+2+1):=⟨1+q.val,by omega⟩
private def no(s:ℕ) {r:ℕ} (q:Fin (r+1)):Fin (s+r+2+1):=⟨s+2+q.val,by omega⟩
private def branch{s r:ℕ} (M:Machine s) (N:Machine r):Machine (s+r+2):=fun q a=>
 if ha:q.val=0 then
  if a=some true then some (yes r (0:Fin (s+1)),.write a)
  else some (no s (0:Fin (r+1)),.write a)
 else if hb:q.val<s+2 then
  (M ⟨q.val-1,by omega⟩ a).map (fun u=>(yes r u.1,u.2))
 else (N ⟨q.val-(s+2),by omega⟩ a).map (fun u=>(no s u.1,u.2))
private theorem on_yes{s r:ℕ}(M:Machine s)(N:Machine r)(q:Fin (s+1))(a:Option Bool):
  branch M N (yes r q) a=(M q a).map (fun u=>(yes r u.1,u.2)):=by
 have ha:(yes r q).val≠0:=by simp only[yes]; omega
 have hb:(yes r q).val<s+2:=by simp only[yes]; omega
 simp only[branch,dite_eq_right ha,dite_eq_left hb]
 have hq:(⟨(yes r q).val-1,by simp only[yes]; omega⟩:Fin (s+1))=q:=by
  apply Fin.ext
  simp[yes]
 rw[hq]
private theorem on_no{s r:ℕ}(M:Machine s)(N:Machine r)(q:Fin (r+1))(a:Option Bool):
  branch M N (no s q) a=(N q a).map (fun u=>(no s u.1,u.2)):=by
 have ha:(no s q).val≠0:=by simp only[no]; omega
 have hb:¬(no s q).val<s+2:=by simp only[no]; omega
 simp only[branch,dite_eq_right ha,dite_eq_right hb]
 have hq:(⟨(no s q).val-(s+2),by simp only[no]; omega⟩:Fin (r+1))=q:=by
  apply Fin.ext
  simp[no]
 rw[hq]
private theorem dispatch{s n:ℕ}(M:Machine s)(P:Machine n)(f:Fin (s+1)→Fin (n+1))
  (x y:Word) (t:ℕ)
  (start:P 0 (Tape.mk₁ (x.map some)).head=
   some (f 0,.write (Tape.mk₁ (x.map some)).head))
  (next:∀q a,P (f q) a=(M q a).map (fun u=>(f u.1,u.2)))
  (run:Clean M x y t):Clean P x y (t+1):=by
 obtain ⟨k,z,hk,he,hh,hy⟩:=run
 have h0:tick P (some (TM0.init (x.map some)))=
   some (liftC f (TM0.init (x.map some):Cfg s)):=by
  change (P 0 (Tape.mk₁ (x.map some)).head).map _=_
  rw[start]
  change some (⟨f 0,(Tape.mk₁ (x.map some)).write (Tape.mk₁ (x.map some)).head⟩:Cfg n)=_
  rw[Tape.write_self]
  rfl
 have h1:=sim M P f (by
  intro q c j u h
  rw[next,h]
  rfl) (TM0.init (x.map some)) z k he
 refine ⟨k+1,liftC f z,by omega,?_,?_,hy⟩
 ·rw[Function.iterate_succ_apply,h0,h1]
 ·have hz:M z.q z.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hh
  change (P (f z.q) z.Tape.head).map _=none
  rw[next,hz]
  rfl
private theorem pad_time(n a b p q:ℕ)(hab:a≤b)(hpq:p≤q):
  a*(n+1)^p+1≤(b+1)*(n+1)^q:=by
 have h1:=Nat.mul_le_mul hab (Nat.pow_le_pow_right (Nat.succ_pos n) hpq)
 have h2:=Nat.one_le_pow q (n+1) (Nat.succ_pos n)
 rw[Nat.add_mul,one_mul]
 exact Nat.add_le_add h1 h2
private theorem by_head{ι:Type}(x y:ι→Word)
  (ht:PC (fun i:{i // (x i).head?=some true}=>x i.val) (fun i=>y i.val))
  (hf:PC (fun i:{i // (x i).head?≠some true}=>x i.val) (fun i=>y i.val)):
  PC x y:=by
 obtain ⟨s,M,a,p,yesRun⟩:=ht
 obtain ⟨r,N,b,q,noRun⟩:=hf
 refine ⟨s+r+2,branch M N,a+b+1,p+q,fun i=>?_⟩
 by_cases h:(x i).head?=some true
 ·apply LoopTM.monoC _ (pad_time (x i).length a (a+b) p (p+q)
   (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  apply dispatch M (branch M N) (yes r) _ _ _ _ (on_yes M N) (yesRun ⟨i,h⟩)
  have he:(Tape.mk₁ ((x i).map some)).head=some true:=by
   generalize x i=w at*
   cases w with
   | nil=>cases h
   | cons bit w=>exact h
  rw[he]
  rfl
 ·apply LoopTM.monoC _ (pad_time (x i).length b (a+b) q (p+q)
   (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  apply dispatch N (branch M N) (no s) _ _ _ _ (on_no M N) (noRun ⟨i,h⟩)
  have he:(Tape.mk₁ ((x i).map some)).head≠some true:=by
   generalize x i=w at*
   cases w with
   | nil=>exact h
   | cons bit w=>exact h
  simp only[branch,Fin.val_zero,dite_eq_left (rfl:(0:ℕ)=0),ite_eq_right he]
private theorem remove_flag{ι:Type}(b:ι→Bool)(x:ι→Word):
  PC (fun i=>b i::x i) x:=
 Reg.delAt 0 (fun _=>[]) (fun _=>rfl) b x
private theorem restrict{ι κ:Type}{x y:ι→Word}(h:PC x y)(f:κ→ι):
  PC (fun i=>x (f i)) (fun i=>y (f i)):=by
 obtain ⟨s,M,c,p,run⟩:=h
 exact ⟨s,M,c,p,fun i=>run (f i)⟩
end CondTM
namespace LoopTM
open BindTM CondTM
private abbrev Reach{ι:Type} (k:ι→ℕ):={e:ι×ℕ // e.2≤k e.1}
private theorem guardPC{ι:Type}(x:ι→ℕ→Word)(k:ι→ℕ)(guard:ι→ℕ→Bool)
  (go:∀i,∀j<k i,guard i j=true) (stop:∀i,guard i (k i)=false)
  (count:∃c d:ℕ,∀i,k i≤c*((x i 0).length+1)^d)
  (width:∃b q:ℕ,∀i,∀j<k i,(x i j).length+1≤b*((x i 0).length+1)^q)
  (body:PC (fun e:Edge k=>x e.val.1 e.val.2)
    (fun e:Edge k=>x e.val.1 (e.val.2+1)))
  (checker:PC (fun e:Reach k=>x e.val.1 e.val.2)
    (fun e=>guard e.val.1 e.val.2::x e.val.1 e.val.2)):
  PC (fun i=>x i 0) (fun i=>x i (k i)):=by
 let y (i:ι) (j:ℕ):Word:=guard i j::x i j
 have init:PC (fun i=>x i 0) (fun i=>y i 0):=
  CondTM.restrict checker (fun i=>⟨(i,0),Nat.zero_le _⟩)
 have iter:PC (fun e:Edge k=>y e.val.1 e.val.2)
   (fun e=>y e.val.1 (e.val.2+1)):=
  seqC
   (remove_flag (fun e:Edge k=>guard e.val.1 e.val.2) (fun e=>x e.val.1 e.val.2))
   (seqC body (CondTM.restrict checker
    (fun e:Edge k=>⟨(e.val.1,e.val.2+1),e.property⟩)))
 have done:PC (fun i=>y i (k i)) (fun i=>x i (k i)):=
  remove_flag (fun i=>guard i (k i)) (fun i=>x i (k i))
 refine seqC init (seqC ?_ done)
 apply iteratePC y k _ _ _ _ iter
 ·intro i j hj
  simp[y,go i j hj]
 ·intro i
  simp[y,stop i]
 ·obtain ⟨c,d,hc⟩:=count
  refine ⟨c,d,fun i=>le_trans (hc i) ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp[y]) _)
 ·obtain ⟨b,q,hb⟩:=width
  refine ⟨b+1,q,fun i j hj=>?_⟩
  rw[show (y i j).length=(x i j).length+1 from rfl]
  exact le_trans (Nat.succ_le_succ (hb i j hj))
   (le_trans (pad_time _ b b q q le_rfl le_rfl)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp[y]) _)))
end LoopTM
namespace CondTM
open BindTM Reg
private def remember(b:Bool):Fin 4:=if b then 2 else 1
private def readback:Machine 3:=fun q a=>
 match q.val with
 | 0=>some (remember (a.getD false),.move .left)
 | 1=>if a.isSome then some (1,.move .left) else some (3,.write (some false))
 | 2=>if a.isSome then some (2,.move .left) else some (3,.write (some true))
 | _=>none
private theorem remember_left(b:Bool)(l r:Word):
  run readback (L (remember b) l r) (R 3 [] (b::(l.reverse++r))) (l.length+1):=by
 induction l generalizing r with
 | nil=>cases b <;> rfl
 | cons v l ih=>
  have h:run readback (L (remember b) (v::l) r) (L (remember b) l (v::r)) 1:=by
   cases b <;> rfl
  simpa only[List.reverse_cons,append_assoc,singleton_append,length_cons,
   Nat.one_add] using Reg.chain h (ih (v::r))
private theorem readback_run(l r:Word):
  run readback (R 0 l.reverse r) (R 3 [] (r.headD false::(l++r))) (l.length+2):=by
 have h:run readback (R 0 l.reverse r) (L (remember (r.headD false)) l.reverse r) 1:=by
  apply Reg.moveL
  cases r <;> rfl
 have g:=remember_left (r.headD false) l.reverse r
 rw[List.reverse_reverse,length_reverse] at g
 rw[show l.length+2=1+(l.length+1) by omega]
 exact Reg.chain h g
private theorem peek{ι:Type}(k:ℕ)(l:ι→List ℕ)(rest:ι→Word)
  (hlen:∀i,(l i).length=k):
  PC (fun i=>(l i).flatMap field++rest i)
   (fun i=>(rest i).headD false::((l i).flatMap field++rest i)):=by
 refine ⟨k+3,seek k readback,2,1,fun i=>?_⟩
 apply seek_clean k readback (l i) (hlen i) (rest i) _ _ _ _
  (readback_run ((l i).flatMap field) (rest i)) rfl rfl
 rw[length_append,pow_one]
 omega
end CondTM
namespace Reg
open BindTM LoopTM
variable {ι:Type}
private def layout(p:Word) (a b c:ℕ) (r:Word):Word:=
 field a++(field b++(p++(field c++r)))
private theorem drain_step(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (a c:ι→ℕ) (r:ι→Word):
  PC (fun j=>layout ((xs j).flatMap field) (a j) (a j) (c j) (r j))
   (fun j=>layout ((xs j).flatMap field) (a j+1) (a j+1) (c j-1) (r j)):=by
 have h₀:=decr (i+2) (fun j=>a j::a j::xs j)
  (by intro j; simp[hx]) c r
 have h₁:=incr 1 (fun j=>[a j]) (fun _=>rfl) a
  (fun j=>(xs j).flatMap field++(field (c j-1)++r j))
 have h₂:=incr 0 (fun _=>[]) (fun _=>rfl) a
  (fun j=>field (a j+1)++((xs j).flatMap field++(field (c j-1)++r j)))
 simp only[flatMap_cons,flatMap_nil,append_nil,List.nil_append,
  append_assoc] at h₀ h₁ h₂
 exact seqC (seqC h₀ h₁) h₂
private theorem refill_step(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (a b c:ι→ℕ) (r:ι→Word):
  PC (fun j=>layout ((xs j).flatMap field) (a j) (b j) (c j) (r j))
   (fun j=>layout ((xs j).flatMap field) (a j-1) (b j) (c j+1) (r j)):=by
 have h₀:=incr (i+2) (fun j=>a j::b j::xs j)
  (by intro j; simp[hx]) c r
 have h₁:=decr 0 (fun _=>[]) (fun _=>rfl) a
  (fun j=>field (b j)++((xs j).flatMap field++(field (c j+1)++r j)))
 simp only[flatMap_cons,flatMap_nil,List.nil_append,append_assoc] at h₀ h₁
 exact seqC h₀ h₁
private def drain(p r:Word) (m j:ℕ):Word:=layout p j j (m-j) r
private def refill(p r:Word) (m j:ℕ):Word:=layout p (m-j) m j r
private theorem drain_body(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun e:Edge m=>drain ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) e.val.2)
   (fun e=>drain ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) (e.val.2+1)):=by
 simpa only[drain,Nat.sub_sub] using
  drain_step i (fun e:Edge m=>xs e.val.1) (fun e=>hx e.val.1)
   (fun e=>e.val.2) (fun e=>m e.val.1-e.val.2) (fun e=>r e.val.1)
private theorem refill_body(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun e:Edge m=>refill ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) e.val.2)
   (fun e=>refill ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) (e.val.2+1)):=by
 simpa only[refill,Nat.sub_sub] using
  refill_step i (fun e:Edge m=>xs e.val.1) (fun e=>hx e.val.1)
   (fun e=>m e.val.1-e.val.2) (fun e=>m e.val.1) (fun e=>e.val.2) (fun e=>r e.val.1)
private theorem posFld(n:ℕ)(hn:0<n)(r:Word):
  (field n++r).head?=some true:=by
 cases n with
 | zero=>omega
 | succ n=>rw[field,List.replicate_succ]; rfl
private theorem restore(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>layout ((xs j).flatMap field) (m j) (m j) 0 (r j))
   (fun j=>layout ((xs j).flatMap field) 0 (m j) (m j) (r j)):=by
 have h:PC
   (fun j=>refill ((xs j).flatMap field) (r j) (m j) 0)
   (fun j=>refill ((xs j).flatMap field) (r j) (m j) (m j)):=by
  refine iteratePC (fun j=>refill ((xs j).flatMap field) (r j) (m j)) m
   ?_ ?_ ?_ ?_ (refill_body i xs hx m r)
  ·intro j t ht
   exact posFld (m j-t) (by omega) _
  ·intro j
   simp only[refill,layout,Nat.sub_self]
   exact fun h=>Bool.false_ne_true (Option.some.inj h)
  ·refine ⟨1,1,fun j=>?_⟩
   simp only[refill,layout,field,length_append,length_replicate,one_mul,pow_one]
   omega
  ·refine ⟨1,1,fun j t ht=>?_⟩
   simp only[refill,layout,field,length_append,length_replicate,one_mul,pow_one]
   omega
 simpa only[refill,Nat.sub_zero,Nat.sub_self] using h
end Reg
namespace Reg
open BindTM LoopTM
variable {ι:Type}
private theorem duplicate(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>layout ((xs j).flatMap field) 0 0 (m j) (r j))
   (fun j=>layout ((xs j).flatMap field) (m j) (m j) 0 (r j)):=by
 let guard (j:ι) (t:ℕ):=(field (m j-t)++r j).headD false
 have h:PC
   (fun j=>drain ((xs j).flatMap field) (r j) (m j) 0)
   (fun j=>drain ((xs j).flatMap field) (r j) (m j) (m j)):=by
  refine guardPC (fun j=>drain ((xs j).flatMap field) (r j) (m j)) m guard
   ?_ ?_ ?_ ?_ (drain_body i xs hx m r) ?_
  ·intro j t ht
   have hp:=posFld (m j-t) (by omega) (r j)
   unfold guard
   revert hp
   cases (field (m j-t)++r j) <;> simp
  ·intro j
   simp only[guard,Nat.sub_self]
   rfl
  ·refine ⟨1,1,fun j=>?_⟩
   simp only[drain,layout,field,length_append,length_replicate,one_mul,pow_one]
   omega
  ·refine ⟨2,1,fun j t ht=>?_⟩
   simp only[drain,layout,field,length_append,length_replicate,pow_one]
   omega
  ·simpa only[drain,layout,guard,flatMap_cons,append_assoc] using
    CondTM.peek (i+2) (fun e:Reach m=>e.val.2::e.val.2::xs e.val.1)
     (fun e=>field (m e.val.1-e.val.2)++r e.val.1)
     (by intro e; simp[hx])
 simpa only[drain,Nat.sub_zero,Nat.sub_self] using h
private theorem copy(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++(field (m j)++r j))
   (fun j=>field (m j)++((xs j).flatMap field++(field (m j)++r j))):=by
 let x (j:ι):=(xs j).flatMap field++(field (m j)++r j)
 have setup:PC x (fun j=>layout ((xs j).flatMap field) 0 0 (m j) (r j)):=
  seqC (insAt 0 (fun _=>[]) (fun _=>rfl) false x)
   (insAt 0 (fun _=>[]) (fun _=>rfl) false (fun j=>false::x j))
 have finish:=CondTM.remove_flag (fun _=>false) (fun j=>field (m j)++x j)
 exact seqC setup (seqC (duplicate i xs hx m r)
  (seqC (restore i xs hx m r) finish))
end Reg
namespace Reg
open BindTM
private def terminate:Machine 3:=fun q a=>
 match q.val with
 | 0=>if a.isSome then some (0,.move .right) else some (1,.write (some false))
 | 1=>some (2,.move .left)
 | 2=>if a.isSome then some (2,.move .left) else some (3,.move .right)
 | _=>none
private theorem rewind(l r:Word):
  run terminate (L 2 l r) (R 3 [] (l.reverse++r)) (l.length+1):=by
 induction l generalizing r with
 | nil=>exact moveR _ _ rfl
 | cons b l ih=>
  have h:run terminate (L 2 (b::l) r) (L 2 l (b::r)) 1:=rfl
  simpa only[List.reverse_cons,append_assoc,singleton_append,length_cons,
   Nat.one_add] using chain h (ih (b::r))
private theorem seekEnd(l r:Word):
  run terminate (R 0 l r) (R 1 (r.reverse++l) [false]) (r.length+1):=by
 induction r generalizing l with
 | nil=>rfl
 | cons b r ih=>
  have h:run terminate (R 0 l (b::r)) (R 0 (b::l) r) 1:=rfl
  simpa only[List.reverse_cons,append_assoc,singleton_append,length_cons,
   Nat.one_add] using chain h (ih (b::l))
private theorem initialField:PC (fun n=>List.replicate n true) field:=by
 refine ⟨3,terminate,3,1,fun n=>?_⟩
 let w:=List.replicate n true
 have a:=seekEnd [] w
 rw[append_nil] at a
 have b:run terminate (R 1 w.reverse [false]) (L 2 w.reverse [false]) 1:=moveL _ _ rfl
 have c:=rewind w.reverse [false]
 rw[length_reverse,List.reverse_reverse] at c
 have h:=chain (chain a b) c
 refine ⟨_,_,?_,h,rfl,rfl⟩
 simp only[w,length_replicate,pow_one]
 omega
end Reg
namespace Lang
open BindTM
variable {ι:Type}
private def enc(v:Env) (w:Word):Word:=v.flatMap field++w
private structure Frame(v r:ι→Env)(d:ℕ):Prop where
 size:∀i,(r i).length=d
 lookup:∀j,∃k:ℕ,∀i,read j (v i)=read k (r i)
 width:∀i,((v i).flatMap field).length≤((r i).flatMap field).length
private def Eval(f:Env→ℕ):Prop:=
 ∀{ι:Type} {v r:ι→Env} {d:ℕ},Frame v r d→∀w:ι→Word,
  PC (fun i=>enc (r i) (w i))
   (fun i=>field (f (v i))++enc (r i) (w i))
private def Writes(g:Env→Word):Prop:=
 ∀{ι:Type} {v r:ι→Env} {d:ℕ},Frame v r d→∀w:ι→Word,
  PC (fun i=>enc (r i) (w i))
   (fun i=>enc (r i) (g (v i)++w i))
private theorem Frame.pre{v r:ι→Env} {d}(h:Frame v r d)(m:ι→ℕ):
  Frame v (fun i=>m i::r i) (d+1):=by
 refine ⟨fun i=>by simp[h.size],fun j=>?_,fun i=>?_⟩
 ·obtain ⟨k,hk⟩:=h.lookup j
  exact ⟨k+1,hk⟩
 ·simp only[flatMap_cons,length_append]
  exact (h.width i).trans (Nat.le_add_left _ _)
private theorem Frame.extend{v r:ι→Env} {d}(h:Frame v r d)(m:ι→ℕ):
  Frame (fun i=>m i::v i) (fun i=>m i::r i) (d+1):=by
 refine ⟨(h.pre m).size,fun j=>?_,fun i=>?_⟩
 ·cases j with
  | zero=>exact ⟨0,fun i=>rfl⟩
  | succ j=>exact (h.pre m).lookup j
 ·simp only[flatMap_cons,length_append]
  exact Nat.add_le_add_left (h.width i) _
private theorem Frame.pull{v r:ι→Env} {d}(h:Frame v r d){J:Type}(p:J→ι):
  Frame (v∘p) (r∘p) d:=by
 refine ⟨fun j=>h.size (p j),fun i=>?_,fun j=>h.width (p j)⟩
 obtain ⟨k,hk⟩:=h.lookup i
 exact ⟨k,fun j=>hk (p j)⟩
end Lang
namespace Lang
open BindTM LoopTM
variable {ι:Type}
private theorem markLen(m:ℕ):(field m).length=m+1:=by simp[field]
private theorem pushConst(n:ℕ)(w:ι→Word):
  PC w (fun i=>field n++w i):=by
 induction n with
 | zero=>exact Reg.insAt 0 (fun _=>[]) (fun _=>rfl) false w
 | succ n ih=>
  exact seqC ih (Reg.incr 0 (fun _=>[]) (fun _=>rfl) (fun _=>n) w)
private theorem down1(n:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (n i)++w i) (fun i=>field (n i-1)++w i):=
 Reg.decr 0 (fun _=>[]) (fun _=>rfl) n w
private theorem countDn(k:ι→ℕ)(r:ι→ℕ→Word)
  (width:∃b q:ℕ,∀i,∀j<k i,(r i j).length≤b*(k i+(r i 0).length+1)^q)
  (step:PC (fun e:Edge k=>field (k e.val.1-e.val.2)++r e.val.1 e.val.2)
    (fun e=>field (k e.val.1-e.val.2)++r e.val.1 (e.val.2+1))):
  PC (fun i=>field (k i)++r i 0) (fun i=>r i (k i)):=by
 let x:=fun i j=>field (k i-j)++r i j
 have run:PC (fun i=>x i 0) (fun i=>x i (k i)):=by
  apply iteratePC x k
  ·intro i j hj
   have e:k i-j=(k i-(j+1))+1:=by omega
   simp[x,e,field,List.replicate_succ]
  ·intro i
   simp[x,field]
  ·refine ⟨1,1,fun i=>?_⟩
   simp only[x,length_append,markLen,pow_one,one_mul]
   omega
  ·obtain ⟨b,q,h⟩:=width
   refine ⟨b+1,max q 1,fun i j hj=>?_⟩
   simp only[x,length_append,markLen,Nat.sub_zero]
   have pos:1≤k i+1+(r i 0).length+1:=by omega
   have h1:=Nat.mul_le_mul_left b
    (Nat.pow_le_pow_left (show k i+(r i 0).length+1≤k i+1+(r i 0).length+1 by omega) q)
   have h2:=Nat.mul_le_mul_left b (Nat.pow_le_pow_right pos (le_max_left q 1))
   have h3:=Nat.pow_le_pow_right pos (le_max_right q 1)
   rw[pow_one] at h3
   rw[Nat.add_mul,one_mul]
   have h4:=h i j hj
   omega
  ·simpa only[x,Nat.sub_sub] using (seqC step
    (down1 (fun e:Edge k=>k e.val.1-e.val.2)
     (fun e=>r e.val.1 (e.val.2+1))))
 simp only[x,Nat.sub_self,Nat.sub_zero] at run
 exact seqC run (Reg.delAt 0 (fun _=>[]) (fun _=>rfl)
  (fun _=>false) (fun i=>r i (k i)))
private theorem ignoreStep(x:ι→Word):PC x x:=by
 exact ⟨0,fun _ _=>none,0,0,fun i=>⟨0,Turing.TM0.init ((x i).map some),Nat.zero_le _,rfl,rfl,rfl⟩⟩
private theorem wipe(k:ι→ℕ) (x:ι→Word):PC (fun i=>field (k i)++x i) x:=by
 apply countDn k (fun i _=>x i)
 ·exact ⟨1,1,fun i j _=>by rw[pow_one,one_mul];omega⟩
 ·exact ignoreStep _
end Lang
namespace Lang
open BindTM LoopTM
variable {ι:Type}
private theorem loadReg(j:ℕ):Eval (read j):=by
 intro ι v r d h w
 obtain ⟨k,hk⟩:=h.lookup j
 simp only[hk]
 by_cases p:k<d
 ·have lt (i:ι):k<(r i).length:=by rw[h.size]; exact p
  have len (i:ι):((r i).take k).length=k:=by
   rw[List.length_take,min_eq_left (lt i).le]
  have e (i:ι):enc (r i) (w i)=
    ((r i).take k).flatMap field++
     (field (read k (r i))++enc ((r i).drop (k+1)) (w i)):=by
   have e':=List.take_append_drop k (r i)
   rw[List.drop_eq_getElem_cons (lt i)] at e'
   have E:=congrArg (fun t=>enc t (w i)) e'.symm
   simpa only[enc,List.flatMap_append,flatMap_cons,append_assoc,read,
    List.getElem?_eq_getElem (lt i),Option.getD_some] using E
  simp only[e]
  exact Reg.copy k (fun i=>(r i).take k) len (fun i=>read k (r i))
   (fun i=>enc ((r i).drop (k+1)) (w i))
 ·have e (i:ι):read k (r i)=0:=by
   have l:(r i).length≤k:=by rw[h.size];omega
   simp[read,List.getElem?_eq_none l]
  simp only[e]
  exact pushConst 0 _
private theorem sumPair(a b:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (b i)++(field (a i)++w i))
   (fun i=>field (a i+b i)++w i):=by
 apply countDn b (fun i j=>field (a i+j)++w i)
 ·refine ⟨1,1,fun i j hj=>?_⟩
  simp only[length_append,markLen,pow_one,one_mul]
  omega
 ·simpa only[flatMap_cons,flatMap_nil,append_nil,Nat.add_assoc] using
   Reg.incr 1 (fun e:Edge b=>[b e.val.1-e.val.2]) (fun _=>rfl)
    (fun e=>a e.val.1+e.val.2) (fun e=>w e.val.1)
private theorem diffPair(a b:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (b i)++(field (a i)++w i))
   (fun i=>field (a i-b i)++w i):=by
 apply countDn b (fun i j=>field (a i-j)++w i)
 ·refine ⟨1,1,fun i j _=>?_⟩
  simp only[length_append,markLen,pow_one,one_mul]
  omega
 ·simpa only[flatMap_cons,flatMap_nil,append_nil,Nat.sub_sub] using
   Reg.decr 1 (fun e:Edge b=>[b e.val.1-e.val.2]) (fun _=>rfl)
    (fun e=>a e.val.1-e.val.2) (fun e=>w e.val.1)
private theorem Eval.bin{f g}(h:Eval f)(q:Eval g)(op:ℕ→ℕ→ℕ)
  (two:∀{J:Type} (a b:J→ℕ) (w:J→Word),
   PC (fun i=>field (b i)++(field (a i)++w i))
    (fun i=>field (op (a i) (b i))++w i)):
  Eval (fun v=>op (f v) (g v)):=by
 intro ι v r d t w
 let a:=fun i=>f (v i)
 let b:=fun i=>g (v i)
 have hq:=q (t.pre a) w
 simp only[enc,flatMap_cons,append_assoc] at hq
 exact seqC (seqC (h t w) hq) (two a b (fun i=>enc (r i) (w i)))
private theorem fieldHead(n:ℕ) (x:Word):(field n++x).head?=some true↔0<n:=by
 cases n with
 | zero=>simp[field]
 | succ n=>simp[field,List.replicate_succ]
private theorem Eval.branch{a b f g}(ha:Eval a)(hb:Eval b)(hf:Eval f)(hg:Eval g):
  Eval (fun v=>if a v<b v then f v else g v):=by
 intro ι v r d t w
 let m:=fun i=>b (v i)-a (v i)
 let x:=fun i=>enc (r i) (w i)
 let z:=fun i=>field (m i)++x i
 have first:PC x z:=(Eval.bin hb ha Nat.sub diffPair) t w
 refine seqC first (CondTM.by_head z _ ?_ ?_)
 ·let J:={i // (z i).head?=some true}
  have he (i:J):a (v i.val)<b (v i.val):=Nat.sub_pos_iff_lt.mp
   ((fieldHead (m i.val) (x i.val)).mp i.property)
  simp only[he,ite_true]
  exact seqC (wipe (fun i:J=>m i.val) (fun i=>x i.val))
   (hf (t.pull (fun i:J=>i.val)) (fun i=>w i.val))
 ·let J:={i // (z i).head?≠some true}
  have he (i:J):¬a (v i.val)<b (v i.val):=fun hl=>i.property
   ((fieldHead (m i.val) (x i.val)).mpr (Nat.sub_pos_of_lt hl))
  simp only[he,ite_false]
  exact seqC (wipe (fun i:J=>m i.val) (fun i=>x i.val))
   (hg (t.pull (fun i:J=>i.val)) (fun i=>w i.val))
end Lang
namespace Lang
open BindTM LoopTM
variable {ι:Type}
private theorem accumulate(a t z:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (t i)++(field (a i)++(field (z i)++w i)))
   (fun i=>field (t i)++(field (a i)++(field (z i+a i)++w i))):=by
 let r:=fun i j=>field (t i)++(field (a i)++(field (z i+j)++w i))
 have duplicate:PC (fun i=>r i 0) (fun i=>field (a i)++r i 0):=by
  simpa only[r,Nat.add_zero,flatMap_cons,flatMap_nil,append_nil] using
   Reg.copy 1 (fun i=>[t i]) (fun _=>rfl) a (fun i=>field (z i)++w i)
 refine seqC duplicate (countDn a r ?_ ?_)
 ·refine ⟨1,1,fun i j hj=>?_⟩
  simp only[r,length_append,markLen,pow_one,one_mul]
  omega
 ·simpa only[r,flatMap_cons,flatMap_nil,append_nil,append_assoc,
   Nat.add_assoc] using
   Reg.incr 3 (fun e:Edge a=>
    [a e.val.1-e.val.2,t e.val.1,a e.val.1]) (fun _=>rfl)
    (fun e=>z e.val.1+e.val.2) (fun e=>w e.val.1)
private theorem product(a b:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (b i)++(field (a i)++w i))
   (fun i=>field (a i*b i)++w i):=by
 let r:=fun i j=>field (a i)++(field (a i*j)++w i)
 have setup:PC (fun i=>field (b i)++(field (a i)++w i))
   (fun i=>field (b i)++r i 0):=by
  simpa only[r,Nat.mul_zero,show field 0=[false] from rfl,cons_append,List.nil_append,
   flatMap_cons,flatMap_nil,append_nil,
   append_assoc] using
   Reg.insAt 2 (fun i=>[b i,a i]) (fun _=>rfl) false w
 refine seqC setup (seqC (countDn b r ?_ ?_)
  (wipe a (fun i=>field (a i*b i)++w i)))
 ·refine ⟨2,2,fun i j hj=>?_⟩
  simp only[r,length_append,markLen,Nat.mul_zero]
  let N:=b i+(a i+1+(0+1+(w i).length))+1
  have bound:a i*j≤N^2:=by
   rw[pow_two]
   exact Nat.mul_le_mul (by unfold N; omega) (by unfold N; omega)
  have linear:N≤N^2:=Nat.le_self_pow (by decide) _
  unfold N at bound linear
  omega
 ·simpa only[r,Nat.mul_succ] using
   accumulate (fun e:Edge b=>a e.val.1) (fun e=>b e.val.1-e.val.2)
    (fun e=>a e.val.1*e.val.2) (fun e=>w e.val.1)
end Lang
namespace Lang
private def Majorized(f:Env→ℕ):Prop:=
 ∃c k:ℕ,∀v:Env,f v≤c*((v.flatMap field).length+1)^k
private theorem major_const(a:ℕ):Majorized (fun _=>a):=
 ⟨a,0,by simp⟩
private theorem major_size:Majorized (fun v=>(v.flatMap field).length+1):=
 ⟨1,1,by simp⟩
private theorem major_mono{f g:Env→ℕ}(hf:Majorized f)
  (h:∀v,g v≤f v):Majorized g:=by
 obtain ⟨c,k,hk⟩:=hf
 exact ⟨c,k,fun v=>(h v).trans (hk v)⟩
private theorem major_add{f g:Env→ℕ}(hf:Majorized f)(hg:Majorized g):
  Majorized (fun v=>f v+g v):=by
 obtain ⟨c,k,hk⟩:=hf
 obtain ⟨d,l,hl⟩:=hg
 refine ⟨c+d,max k l,fun v=>?_⟩
 rw[Nat.add_mul]
 have pos:0<(v.flatMap field).length+1:=Nat.succ_pos _
 exact Nat.add_le_add
  ((hk v).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right pos (le_max_left k l))))
  ((hl v).trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_right pos (le_max_right k l))))
private theorem major_mul{f g:Env→ℕ}(hf:Majorized f)(hg:Majorized g):
  Majorized (fun v=>f v*g v):=by
 obtain ⟨c,k,hk⟩:=hf
 obtain ⟨d,l,hl⟩:=hg
 refine ⟨c*d,k+l,fun v=>?_⟩
 rw[pow_add,mul_mul_mul_comm]
 exact Nat.mul_le_mul (hk v) (hl v)
private theorem read_le(v:Env) (i:ℕ):read i v≤(v.flatMap field).length:=by
 induction v generalizing i with
 | nil=>simp[read]
 | cons a v ih=>
  rw[flatMap_cons,length_append]
  cases i with
  | zero=>
   change a≤_
   simp[field]
   omega
  | succ i=>exact (ih i).trans (Nat.le_add_left _ _)
private theorem Num.bound{f}(hf:Num f):
  ∃c k:ℕ,∀v:Env,f v≤c*((v.flatMap field).length+1)^k:=by
 change Majorized f
 induction hf with
 | const a=>exact major_const a
 | var i=>exact major_mono major_size (fun v=>(read_le v i).trans (Nat.le_succ _))
 | add _ _ a b=>exact major_add a b
 | sub _ _ a _=>exact major_mono a (fun _=>Nat.sub_le _ _)
 | mul _ _ a b=>exact major_mul a b
 | cond _ _ _ _ _ _ a b=>
  apply major_mono (major_add a b)
  intro v
  split <;> omega
private theorem calls_le{g:Env→Word}{c k:ℕ}
  (h:∀v:Env,(g v).length≤c*((v.flatMap field).length+1)^k)
  (v:Env) (j:ℕ):
  ((List.range j).reverse.flatMap (fun i=>g (i::v))).length≤
   c*(j+(v.flatMap field).length+1)^(k+1):=by
 let D:=j+(v.flatMap field).length+1
 have each (i:ℕ) (hi:i<j):(g (i::v)).length≤c*D^k:=by
  apply (h _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  dsimp only[D]
  simp only[flatMap_cons,length_append,field,length_replicate,
   length_cons,List.length_nil]
  omega
 have total (m:ℕ) (hm:m≤j):
   ((List.range m).reverse.flatMap (fun i=>g (i::v))).length≤c*D^k*m:=by
  induction m with
  | zero=>simp
  | succ m ih=>
   rw[List.range_succ,List.reverse_append,List.reverse_singleton,singleton_append,
    flatMap_cons,length_append,Nat.mul_succ,Nat.add_comm (c*D^k*m)]
   exact Nat.add_le_add (each m hm) (ih (by omega))
 change _≤c*D^(k+1)
 rw[pow_succ,←Nat.mul_assoc]
 exact (total j le_rfl).trans (Nat.mul_le_mul_left _ (show j≤D by unfold D; omega))
private theorem Print.bound{g}(hg:Print g):
  ∃c k:ℕ,∀v:Env,(g v).length≤c*((v.flatMap field).length+1)^k:=by
 change Majorized (fun v=>(g v).length)
 induction hg with
 | fieldOf h=>
  apply major_mono (major_add h.bound (major_const 1))
  intro v
  simp[field]
 | nil=>exact major_const 0
 | append _ _ a b=>
  simp only[length_append]
  exact major_add a b
 | @loop f g hf _ ih=>
  obtain ⟨c,k,hk⟩:=ih
  obtain ⟨d,l,hl⟩:=major_add hf.bound major_size
  refine ⟨c*d^(k+1),l*(k+1),fun v=>?_⟩
  apply (calls_le hk v (f v)).trans
  rw[Nat.add_assoc,pow_mul,Nat.mul_assoc]
  have h:=Nat.pow_le_pow_left (hl v) (k+1)
  rw[mul_pow] at h
  exact Nat.mul_le_mul_left _ h
private theorem Print.partial_bound{g}(hg:Print g):
  ∃c k:ℕ,∀(v:Env) (j:ℕ),
   ((List.range j).reverse.flatMap (fun i=>g (i::v))).length≤
    c*(j+(v.flatMap field).length+1)^k:=by
 obtain ⟨c,k,h⟩:=hg.bound
 exact ⟨c,k+1,calls_le h⟩
end Lang
namespace Lang
open BindTM LoopTM
private theorem enc_cons(m:ℕ)(r:Env)(w:Word):
  enc (m::r) w=field m++enc r w:=by
 simp only[enc,flatMap_cons,append_assoc]
private theorem write_field{f:Env→ℕ} (ev:Eval f):Writes (fun v=>field (f v)):=by
 intro ι v r d h w
 let k:=fun i=>f (v i)
 let x:=fun i (j:ℕ)=>enc (r i) (field j++w i)
 have zero:PC (fun i=>field (k i)++enc (r i) (w i))
   (fun i=>field (k i)++x i 0):=by
  have e:=Reg.insAt (d+1) (fun i=>k i::r i)
   (fun i=>by simp[h.size]) false w
  simpa only[x,enc,flatMap_cons,append_assoc,
   show field 0=[false] from rfl,singleton_append] using e
 have width:∃b q:ℕ,∀i,∀j<k i,
   (x i j).length≤b*(k i+(x i 0).length+1)^q:=by
  refine ⟨1,1,fun i j hj=>?_⟩
  simp only[x,enc,length_append,markLen,pow_one,one_mul]
  omega
 have step:PC
   (fun e:Edge k=>field (k e.val.1-e.val.2)++x e.val.1 e.val.2)
   (fun e=>field (k e.val.1-e.val.2)++x e.val.1 (e.val.2+1)):=by
  have inc:=Reg.incr (d+1)
   (fun e:Edge k=>(k e.val.1-e.val.2)::r e.val.1)
   (fun e=>by simp[h.size]) (fun e=>e.val.2) (fun e=>w e.val.1)
  simpa only[x,enc,flatMap_cons,append_assoc] using inc
 exact seqC (ev h w) (seqC zero (countDn k x width step))
private def doneText(g:Env→Word) (v:Env) (j:ℕ):Word:=
 (List.range j).reverse.flatMap (fun i=>g (i::v))
private theorem done_succ(g:Env→Word)(v:Env)(j:ℕ):
  doneText g v (j+1)=g (j::v)++doneText g v j:=by
 simp only[doneText,List.range_succ,List.reverse_append,List.reverse_singleton,
  singleton_append,flatMap_cons]
private def dataW{ι:Type}(g:Env→Word)(v r:ι→Env)(w:ι→Word)
  (i:ι) (j:ℕ):Word:=
 field j++enc (r i) (doneText g (v i) j++w i)
private theorem payload_bound{ι:Type}{g:Env→Word}(hg:Print g)
  {v r:ι→Env} {d:ℕ} (h:Frame v r d) (k:ι→ℕ) (w:ι→Word):
  ∃b p:ℕ,∀i,∀j<k i,(dataW g v r w i j).length≤
   b*(k i+(dataW g v r w i 0).length+1)^p:=by
 obtain ⟨c,l,hc⟩:=hg.partial_bound
 refine ⟨c+1,max l 1,fun i j hj=>?_⟩
 let D:=k i+(dataW g v r w i 0).length+1
 have hd:D=k i+(1+((r i).flatMap field).length+(w i).length)+1:=by
  simp only[D,dataW,enc,length_append,markLen]
  have he:(doneText g (v i) 0).length=0:=rfl
  rw[he]
  omega
 have h₁:j+((v i).flatMap field).length+1≤D:=by
  have:=h.width i
  omega
 have pos:0<D:=by omega
 have h₂:(doneText g (v i) j).length≤c*D^(max l 1):=by
  apply (hc (v i) j).trans
  exact Nat.mul_le_mul_left c ((Nat.pow_le_pow_left h₁ l).trans
   (Nat.pow_le_pow_right pos (le_max_left l 1)))
 have h₃:=Nat.pow_le_pow_right pos (le_max_right l 1)
 rw[pow_one] at h₃
 change _≤(c+1)*D^(max l 1)
 rw[Nat.add_mul,one_mul]
 simp only[dataW,enc,length_append,markLen]
 omega
private theorem payload_step{ι:Type}{g:Env→Word}(body:Writes g)
  {v r:ι→Env} {d:ℕ} (h:Frame v r d) (k:ι→ℕ) (w:ι→Word):
  PC
   (fun e:Edge k=>field (k e.val.1-e.val.2)++dataW g v r w e.val.1 e.val.2)
   (fun e=>field (k e.val.1-e.val.2)++dataW g v r w e.val.1 (e.val.2+1)):=by
 let a:=fun e:Edge k=>e.val.1
 let j:=fun e:Edge k=>e.val.2
 let m:=fun e=>k (a e)-j e
 let rest:=fun e=>doneText g (v (a e)) (j e)++w (a e)
 have run:=body (((h.pull a).extend j).pre m) rest
 simp only[enc_cons,Function.comp_apply] at run
 have inc:=Reg.incr 1 (fun e=>[m e]) (fun _=>rfl) j
  (fun e=>enc (r (a e)) (g (j e::v (a e))++rest e))
 simp only[flatMap_cons,flatMap_nil,append_nil] at inc
 have both:=seqC run inc
 simpa only[dataW,done_succ,append_assoc,a,j,m,rest] using both
private theorem write_loop{f:Env→ℕ}{g:Env→Word}(ev:Eval f)
  (hg:Print g) (body:Writes g):
  Writes (fun v=>(List.range (f v)).reverse.flatMap (fun i=>g (i::v))):=by
 intro ι v r d h w
 let k:=fun i=>f (v i)
 have init:=pushConst 0 (fun i=>enc (r i) (w i))
 have count:=ev (h.pre (fun _=>0)) w
 simp only[enc_cons] at count
 have start:PC (fun i=>enc (r i) (w i))
   (fun i=>field (k i)++dataW g v r w i 0):=by
  simpa only[dataW,k,show ∀x,doneText g x 0=[] from fun _=>rfl,
   List.nil_append] using seqC init count
 have loop:=countDn k (dataW g v r w) (payload_bound hg h k w)
  (payload_step body h k w)
 have finish:=wipe k (fun i=>enc (r i) (doneText g (v i) (k i)++w i))
 exact seqC (seqC start loop) finish
private theorem Print.writes{g} (hg:Print g) (numbers:∀f,Num f→Eval f):Writes g:=by
 induction hg with
 | fieldOf hf=>exact write_field (numbers _ hf)
 | nil=>
  intro ι v r d h w
  exact ignoreStep _
 | @append f g _ _ left right=>
  intro ι v r d h w
  simpa only[append_assoc] using
   seqC (right h w) (left h (fun i=>g (v i)++w i))
 | loop hf hb body=>exact write_loop (numbers _ hf) hb body
end Lang
namespace Lang
open BindTM

private theorem evaluate(f:Env→ℕ) (hf:Num f):Eval f:=by
 induction hf with
 | const n=>intro ι v r d h w; exact pushConst n _
 | var j=>exact loadReg j
 | add _ _ a b=>exact a.bin b Nat.add sumPair
 | sub _ _ a b=>exact a.bin b Nat.sub diffPair
 | mul _ _ a b=>exact a.bin b Nat.mul product
 | cond _ _ _ _ a b c d=>exact a.branch b c d
private theorem render{g:Env→Word}(h:Print g):
  PolyTransduces (fun n=>List.replicate n true) (fun n=>g [n]):=by
 have init:PC (fun n=>List.replicate n true) field:=
  Reg.initialField
 have single:Frame (fun n:ℕ=>[n]) (fun n=>[n]) 1:=
  ⟨fun _=>rfl,fun j=>⟨j,fun _=>rfl⟩,fun _=>le_rfl⟩
 have go:PC field (fun n=>field n++g [n]):=by
  simpa only[enc,flatMap_cons,flatMap_nil,append_nil] using
   h.writes evaluate single (fun _=>[])
 obtain ⟨s,M,c,k,hM⟩:=seqC (seqC init go) (wipe id (fun n=>g [n]))
 exact ⟨s,M,c,k,fun n=>forget (hM n)⟩
private theorem generation:Plan.Generator:=by
 intro s M c k
 exact render (printDesc (Plan.fixed M) c k)
end Lang

private theorem bit_thm :
    ∀ (x1 : PEqualBQP.UniformLanguages.Word → Bool), (PEqualBQP.UniformLanguages.PolyTransduces (fun (x2 : PEqualBQP.UniformLanguages.Word) => x2) fun (x2 : PEqualBQP.UniformLanguages.Word) => [x1 x2]) → ∃ (x3 : (x3 : ℕ) → PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.Nand x3), (PEqualBQP.UniformLanguages.Uniform x3 fun {x4 : ℕ} => PEqualBQP.UniformLanguages.Nand.code) ∧ PEqualBQP.UniformLanguages.PolySize x3 ∧ (∀ (x4 : ℕ), PEqualBQP.UniformLanguages.Fresh (x3 x4)) ∧ ∀ (x4 : PEqualBQP.UniformLanguages.Word), PEqualBQP.UniformLanguages.answer x3 x4 = if x1 x4 = Bool.true then (1 : Fin (2 : ℕ)) else (0 : Fin (2 : ℕ)) := by
  intro f h
  exact Net.uniform_bit (Plan.fromGen Lang.generation) f h
end BitMod

open PEqualBQP.UniformLanguages Turing

private theorem either_transduces {ι : Type} (a b : ι → Bool) :
    PolyTransduces (fun i => field 1 ++ [a i] ++ [b i]) (fun i => [a i || b i]) := by
  let machine : Machine 4 := fun q c =>
    if q.val = 0 then some (1, .move .right) else
    if q.val = 1 then some (2, .move .right) else
    if q.val = 2 then some (if c = some true then 3 else 4, .move .right) else
    if q.val = 3 then some (4, .write (some true)) else none
  refine ⟨4, machine, 4, 0, fun i => ?_⟩
  let z : TM0.Cfg (Option Bool) (Fin 5) :=
    ⟨4, ⟨some (a i || b i), ListBlank.mk [some (a i), some false, some true], ListBlank.mk []⟩⟩
  refine ⟨z, ?_, rfl, rfl⟩
  dsimp only [z]
  cases a i
  · exact ⟨⟨⟨3, rfl⟩, show 3 ≤ 4 by decide⟩⟩
  · exact ⟨⟨⟨4, rfl⟩, le_rfl⟩⟩

private theorem uniformNand_subset_P : UniformNand ⊆ P := by
  rintro L ⟨F, uniform, _, _, correct⟩
  refine ⟨fun x => decide (answer F x = 1), ?_, fun x => by
    simpa only [decide_eq_true_eq] using correct x⟩
  have copy : PolyTransduces (id : Word → Word) id := by
    refine ⟨0, fun _ _ => none, 0, 0, fun x => ?_⟩
    exact ⟨_, ⟨StateTransition.EvalsToInTime.refl _ _⟩, rfl, Tape.mk'_right₀ _ _⟩
  have generate : PolyTransduces (fun x : Word => x.map (fun _ => true))
      (fun x => (F x.length).code Nand.code) := by
    obtain ⟨s, M, c, k, run⟩ := uniform
    refine ⟨s, M, c, k, fun x => ?_⟩
    simpa only [List.map_const'] using run x.length
  exact CompMod.comp_thm Word id _ _
    (PairMod.pair_thm Word id id _ (fun _ => true) copy generate)
    (EvalMod.eval_thm Word id (fun x => F x.length))

end PEqualBQP.Outside.L_end_13

theorem PEqualBQP.Outside.L_end_13 :
    ∀ L₁ L₂ : PEqualBQP.UniformLanguages.DecisionLanguage, L₁ ∈ PEqualBQP.UniformLanguages.UniformNand → L₂ ∈ PEqualBQP.UniformLanguages.UniformNand → L₁ ⊔ L₂ ∈ PEqualBQP.UniformLanguages.UniformNand := by
  intro L₁ L₂ h₁ h₂
  obtain ⟨f, hf, ef⟩ := PEqualBQP.Outside.L_end_13.uniformNand_subset_P h₁
  obtain ⟨g, hg, eg⟩ := PEqualBQP.Outside.L_end_13.uniformNand_subset_P h₂
  have joined := PEqualBQP.Outside.L_end_13.PairMod.pair_thm
    PEqualBQP.UniformLanguages.Word id (fun x => [f x]) (fun x => [g x]) id hf
    (by simp only [id_eq, List.map_id_fun]; exact hg)
  have orBit := PEqualBQP.Outside.L_end_13.CompMod.comp_thm
    PEqualBQP.UniformLanguages.Word id _ _ joined
    (PEqualBQP.Outside.L_end_13.either_transduces f g)
  obtain ⟨F, u, b, fresh, ok⟩ :=
    PEqualBQP.Outside.L_end_13.BitMod.bit_thm (fun x => f x || g x) orBit
  refine ⟨F, u, b, fresh, fun x => ?_⟩
  change (x ∈ L₁ ∨ x ∈ L₂) ↔ _
  rw [ef, eg, ok]
  cases f x <;> cases g x <;> decide
