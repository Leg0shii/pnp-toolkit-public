# Glue from the generic free-trace theorem `free_main` to the desk statement, one template per statement shape.
#
# free_main (hc) (t : List (BitVec rows))
#     (h : forall j (hj : j < t.length), exists u in baseS ++ t.take j, exists v in baseS ++ t.take j,
#          t[j] = u &&& v or t[j] = u ||| v)
#     (ht : target in t) : n + 1 <= t.length
# where baseS = [0, ones] ++ base words (statement layout).
from . import emit


def glue(I, sh, statement, kw):
    shape = sh['shape']
    b = len(I.base_s)
    kw = dict(kw)
    kw['STATEMENT'] = statement
    if shape == 'exlist':
        # not exists x1, x1.length = b + n /\ take b x1 = base /\ x1.getD (b + n - 1) 0 = target /\ (0 :: x1).Nodup
        #   /\ forall x2, 0 < x2 -> x2 < n + 1 -> x1.getD (b - 1 + x2) 0 = ones \/ exists operands in take (b - 1 + x2) x1
        kw.update(LEN=b + I.n, B=b, B1=b - 1, NM1=I.n - 1)
        return emit.sub(emit.rd('shapes/exlist.lean'), **kw)
    if shape in ('mem_len_fin', 'forall_notin', 'one_extra_fin'):
        # mem_len_fin  (L-meta-3188): forall t, target in base ++ t -> (forall i : Fin t.length, t.get i notin .. /\
        #                             t.get i != 0 /\ t.get i != -1 /\ exists operands ..) -> n + 1 <= t.length
        # forall_notin (L-meta-2778): forall t, t.length <= n -> (forall j hj, t[j] notin .. /\ exists operands ..)
        #                             -> target notin [0, ones, base..] ++ t
        # one_extra_fin (L-meta-4881): forall x1 in [w], forall t, target in (base ++ [x1]) ++ t ->
        #                             (forall i : Fin t.length, exists operands ..) -> n + 1 <= t.length
        # The sub-terms of the desk statement (base list, target) are found by unification (shape_gen hc _ _ ..).
        kw.update(N1=I.n + 1)
        return emit.sub(emit.rd('shapes/%s.lean' % shape), **kw)
    if shape == 'second_gate_fin':
        # (L-meta-4883, 4881): forall x1 in [second gate words], forall t, target in (base ++ [x1]) ++ t ->
        #   (forall i : Fin t.length, exists operands ..) -> n <= t.length
        # Every listed x1 is one AND/OR step from 0, ones and the base words (checked by the kernel), so x1 :: t
        # is a trace from the base alone; the certificate is the one for the base with gate_bound = n.
        kw.update(GATE2=emit.bitvec_list(sh['second_gates'], I.rows))
        return emit.sub(emit.rd('shapes/second_gate_fin.lean'), **kw)
    if shape == 'foldl_second':
        # (L-meta-4994): forall (x1 : Fin 9) (prog : List (Bool x Nat x Nat)) (x3 : Nat), the word list obtained by
        # folding the program over 0 :: allOnes :: inputs ++ [g1, g1 ||| input x1] has the target at position x3
        # -> n <= prog.length.   g1 = the first gate (an OR of two inputs); certificate: base = inputs + g1, bound n.
        fg = I.cfg['first_gate']
        assert isinstance(fg, dict) and fg['op'] == 'or'
        kw.update(INPUTSW=emit.bitvec_list(I.cfg['inputs'], I.rows), A0=fg['args'][0], A1=fg['args'][1],
                  NIN=len(I.cfg['inputs']))
        return emit.sub(emit.rd('shapes/foldl_second.lean'), **kw)
    if shape == 'circuit_mono':
        # (L-meta-4996, 4998, 5000): forall C : Circuit, C.gates.length = n -> Monotone2 C -> C.output = b + n - 1 ->
        #   (extra hypothesis) -> (first-gate case hypothesis) -> (forall a in edge rows, C.eval (inputs a ++
        #   [first gate value]) = true) -> not forall a in independent rows, ... = false.
        # Rows are bit masks over the inputs, in the order of the canonical layout (one-rows, then zero-rows).
        # Column words of the gate wires form a free AND/OR trace over the base words (ofBools, wires_spec,
        # gate_col); the two extra hypotheses are not used.
        fg = I.cfg['first_gate']
        assert isinstance(fg, dict) and fg['op'] == 'or' and I.identity_layout
        E, Nr = sh['one_rows'], sh['zero_rows']
        nin = len(I.cfg['inputs'])
        for i in range(nin):
            w = sum(((a >> i) & 1) << r for r, a in enumerate(E + Nr))
            assert w == I.cfg['inputs'][i], 'rows do not match the input words'
        kw.update(NIN=nin, A0=fg['args'][0], A1=fg['args'][1], EROWS=emit.nat_list(E), NROWS=emit.nat_list(Nr),
                  B=b, OUT=b + I.n - 1, NM1=I.n - 1)
        return emit.sub(emit.rd('shapes/circuit_mono.lean'), **kw)
    raise SystemExit('unknown statement shape %r' % shape)
