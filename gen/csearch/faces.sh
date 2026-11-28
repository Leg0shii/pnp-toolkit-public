python3 mkinst.py 10 18 0-3,0-7,1-4,1-9,2-5,2-6,3-7,3-9,4-7,4-8,5-6,5-9,6-8,7-8 > face0.txt; head -1 face0.txt; ( time ./cs face0.txt 3000000 ) 2>&1 | grep -E "CLOSED|REACHED|CAP|real"
python3 mkinst.py 10 18 0-8,0-9,1-4,1-9,2-5,2-6,3-7,3-9,4-7,4-8,5-6,5-9,6-8,7-8 > face1.txt; head -1 face1.txt; ( time ./cs face1.txt 3000000 ) 2>&1 | grep -E "CLOSED|REACHED|CAP|real"
python3 mkinst.py 10 18 0-8,0-9,1-3,1-7,2-5,2-6,3-7,3-9,4-7,4-8,5-6,5-9,6-8,7-8 > face2.txt; head -1 face2.txt; ( time ./cs face2.txt 3000000 ) 2>&1 | grep -E "CLOSED|REACHED|CAP|real"
python3 mkinst.py 10 18 0-8,0-9,1-3,1-7,2-4,2-9,3-7,3-9,4-7,4-8,5-6,5-9,6-8,7-8 > face3.txt; head -1 face3.txt; ( time ./cs face3.txt 3000000 ) 2>&1 | grep -E "CLOSED|REACHED|CAP|real"
